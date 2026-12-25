import assert from 'node:assert/strict'
import {existsSync,mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {basename,dirname,join,delimiter} from 'node:path'
import {here,json,read,save,pretty,sha,git,runAsync} from '../../tools/environment.mjs'
import {expectedLog,leanPin} from '../../tools/records.mjs'
import {checkout,environment} from '../../survey/workspace.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from '../../tools/scope-coverage.mjs'
const main=process.env.PEANLIB_SOURCE_ROOT??here(),commit='362077116cce0752d5eaaf81d8a114f7af1c2695'
const affected=json('survey/supplemental-normalized-upgrade/source-type-audit.json').affected
const ledger=JSON.parse(git(main,'show',commit+':sources/scope-evidence.json'))
const bySource=new Map(ledger.entries.map(e=>[e.source,e]))
const base=here('.work/supplemental-normalized-upgrade'),release=join(base,'release')
const outputs='survey/supplemental-normalized-upgrade'
const builds=join(base,'build'),support=join(base,'support'),fragments=join(base,'fragments')
for(const d of [builds,support,fragments,join(release,outputs)])mkdirSync(d,{recursive:true})
const original=p=>readFileSync(join(main,p),'utf8').replaceAll('\r\n','\n')
const checked=(p,digest)=>{const content=original(p);assert.equal(sha(content),digest,'Original source changed '+p);return content}
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}
leanPin()
const ml=environment(checkout(),false)
const lean=(args,cwd,env=stock)=>runAsync('lean',args,{cwd,env,timeout:21600000})
function put(dir,name,data){mkdirSync(dir,{recursive:true});writeFileSync(join(dir,name),data)}
async function compile(name,dir,env){return lean(['--root=.','-o',name+'.olean',name+'.lean'],dir,env)}
const groups=Map.groupBy(affected,r=>r.comparisonPath)
const pnat=[...groups].filter(([path])=>path.startsWith('survey/pnat/'))
const gcd=[...groups].filter(([path])=>path.startsWith('survey/pnat-gcd/'))
const arith=[...groups].filter(([path])=>path.startsWith('survey/pnat-arith/'))
const mode=process.argv[2]??'all',jobs=Number(process.argv[3]??4)
const selected=mode==='smoke'?pnat.slice(0,1):mode==='pnat'?pnat:mode==='gcd'?gcd:mode==='arith'?arith:[...pnat,...gcd,...arith]
assert.ok(selected.length)
const supportPaths=['survey/pnat-gcd/GraphHost.lean','survey/pnat-gcd/Bridge.lean','survey/pnat-arith/ArithmeticBridge.lean']
const supportDeps=new Map(ledger.entries.flatMap(e=>(e.bridgeDependencies??[]).map(x=>[x.path,x])))
if(selected.some(([path])=>!path.startsWith('survey/pnat/'))){
 for(const p of supportPaths){
  const n=basename(p,'.lean'),dep=supportDeps.get(p)
  assert.ok(dep,p)
  const text=checked(p,dep.sha256)
  put(support,n+'.lean',text)
  const env={...(n==='GraphHost'?stock:ml),LEAN_PATH:n==='GraphHost'?'':[support,ml.LEAN_PATH].join(delimiter)}
  const out=await compile(n,support,env)
  put(support,n+'.log',out)
  console.log('SUPPORT VERIFIED',n)
 }
}
function freshBlock(entry,expected,expectedPA){
 const source=entry.source,proof=entry.paCertificate.exact_import.theorem,prefix=proof.split('.').slice(0,-1).join('.')
 return [
  'run_cmd do',
  '  let env ← getEnv',
  '  let source := `'+source,
  '  let proof := `'+proof,
  '  let expectedPA := `'+expectedPA,
  '  let some (.thmInfo raw) := env.find? source | throwError "source missing"',
  '  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"',
  '  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"',
  '  let mut todo : Array Name := #[proof]',
  '  let mut seen : NameSet := {}',
  '  let mut reached := false',
  '  while !todo.isEmpty do',
  '    let current := todo.back!',
  '    todo := todo.pop',
  '    if seen.contains current then continue',
  '    seen := seen.insert current',
  '    let some info := env.find? current | throwError "proof dependency missing"',
  '    let refs := match info with',
  '      | .thmInfo t => t.value.getUsedConstants',
  '      | .defnInfo d => d.value.getUsedConstants',
  '      | _ => {}',
  '    for c in refs do',
  '      if c == source then throwError "source theorem used as proof"',
  '      if c == expectedPA then reached := true',
  '      else if Name.isPrefixOf `'+prefix+' c || (c.toString.startsWith "_private." && (c.toString.splitOn "'+prefix+'").length > 1) then todo := todo.push c',
  '  unless reached do throwError "pinned PA export not reached through saved proof group"',
  '  let proofDeps ← collectAxioms proof',
  '  unless proofDeps.isEmpty do throwError "saved normalized theorem not axiom-free"',
  '  let mut rawDeps : Array String := #[]',
  '  for c in raw.type.getUsedConstants do',
  '    for ax in ← collectAxioms c do',
  '      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString',
  '  let expected : Array String := #'+JSON.stringify(expected),
  '  unless rawDeps.size == expected.size && expected.all rawDeps.contains do throwError "source type dependencies disagree"',
  '  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"',
  '  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false',
  '  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"',
  '  IO.println ((toJson rawDeps).compress)',
  '#print axioms '+proof,
  ''
 ].join('\n')
}
function replacement(entry,comparison,freshPath,fresh,reportPath,report,deps){
 const copy=structuredClone(entry),e=copy.paCertificate.exact_import
 const type=normalizedTypeForDeclaration(comparison,e.theorem)
 copy.normalized=true;copy.mathlibTypeAxioms=deps;copy.normalizedType=type
 for(const d of copy.bridgeDependencies??[])d.axioms=[]
 e.previous_fresh_import_path=e.fresh_import_path;e.previous_fresh_import_sha256=e.fresh_import_sha256
 Object.assign(e,{normalized:true,source_type_axioms:deps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',
  fresh_import_path:freshPath,fresh_import_sha256:sha(fresh),fresh_import_report_path:reportPath,fresh_import_report_sha256:sha(report)})
 auditExactMode(copy,comparison,fresh,report)
 return copy
}
async function processGroup([comparisonPath,records]){
 const id=sha(comparisonPath).slice(0,16),frag=join(fragments,id+'.json')
 if(existsSync(frag))return
 const dir=join(builds,id),out=join(release,outputs,id)
 mkdirSync(dir,{recursive:true});mkdirSync(out,{recursive:true})
 const first=bySource.get(records[0].source),c=first.paCertificate
 const receiptPath=c.evidence_path,folder=dirname(receiptPath),receipt=JSON.parse(original(receiptPath))
 const replayPath=c.replay_path??folder+'/Replay.lean',replay=checked(replayPath,receipt.sha256.replay)
 const arithmeticMeta=JSON.parse(original(folder+'/arithmetic.json')),arithmetic=checked(folder+'/Arithmetic.lean',arithmeticMeta.sha256)
 const comparison=checked(comparisonPath,first.paCertificate.exact_import.comparison_sha256)
 assert.equal(sha(comparison),first.bridgeSHA256)
 for(const r of records){
  const e=bySource.get(r.source)
  assert.equal(e.paCertificate.evidence_path,receiptPath)
  assert.equal(e.paCertificate.exact_import.comparison_sha256,sha(comparison))
  for(const d of e.bridgeDependencies??[])assert.equal(sha(original(d.path)),d.sha256)
 }
 put(dir,'Replay.lean',replay);put(dir,'Arithmetic.lean',arithmetic);put(dir,'ScopeExact.lean',comparison)
 const replayAudit=await compile('Replay',dir,stock);assert.equal(replayAudit,receipt.standalone)
 const arithmeticAudit=await compile('Arithmetic',dir,{...stock,LEAN_PATH:dir});assert.equal(arithmeticAudit,expectedLog(arithmeticMeta.zeroAxiomDeclarations))
 const env={...ml,LEAN_PATH:[dir,support,ml.LEAN_PATH].join(delimiter)}
 const host=await compile('ScopeExact',dir,env);put(dir,'Host.log',host)
 const fresh='import ScopeExact\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nset_option maxHeartbeats 8000000\n'+records.map(r=>freshBlock(bySource.get(r.source),r.actualSourceTypeAxioms,'Replay.arithmetic')).join('\n')
 const name='CheckNormalized.lean',freshPath=outputs+'/'+id+'/'+name
 put(dir,name,fresh)
 const log=await lean([name],dir,env)
 const lines=log.trimEnd().split('\n');assert.equal(lines.length,records.length*2,'Unexpected fresh output')
 const replacements=[]
 for(let i=0;i<records.length;i++){
  const r=records[i],entry=bySource.get(r.source),deps=JSON.parse(lines[i*2]),report=lines.slice(i*2,i*2+2).join('\n')+'\n'
  assert.deepEqual([...deps].sort(),r.actualSourceTypeAxioms)
  assert.equal(lines[i*2+1]+'\n',expectedLog([entry.paCertificate.exact_import.theorem]))
  const reportName='ExactImport-'+i+'.log',reportPath=outputs+'/'+id+'/'+reportName
  replacements.push(replacement(entry,comparison,freshPath,fresh,reportPath,report,deps))
  put(out,reportName,report)
 }
 put(out,name,fresh);put(fragments,id+'.json',pretty(replacements))
 console.log('VERIFIED',id,records.length,records.map(r=>r.source).join(','))
}
let index=0,failed=0
await Promise.all(Array.from({length:jobs},async()=>{while(index<selected.length){const g=selected[index++];try{await processGroup(g)}catch(e){failed++;console.log('FAIL',g[0],e.message.slice(-1800))}}}))
console.log('DONE',mode,'groups',selected.length,'failed',failed)
if(failed)process.exitCode=1
