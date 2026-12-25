import assert from 'node:assert/strict'
import {existsSync,mkdirSync,readFileSync,writeFileSync} from 'node:fs'
import {basename,dirname,join,delimiter} from 'node:path'
import {here,json,read,save,pretty,sha,git,run,runAsync,peanis,checkerPin} from '../../tools/environment.mjs'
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
const selected=[...groups].filter(([p])=>p.startsWith('survey/int-tranche-'))
const intBuild=join(base,'int-aggregate');mkdirSync(intBuild,{recursive:true})
checkerPin()
const peanisRelease=join(peanis,'.lake','build','lib','lean')
const aggregatePaths=[
 'survey/int-tranche-one/host/SignedEncoding.lean',
 'survey/int-tranche-one/host/IntSemantic.lean',
 'survey/int-tranche-one/host/IntTrancheReplays.lean',
 'survey/int-tranche-one/host/IntPorts.lean',
 'survey/int-tranche-two/host/IntMoreReplays.lean',
 'survey/int-tranche-two/host/IntMagnitudePorts.lean'
]
const stockHost={...stock,LEAN_PATH:[intBuild,peanisRelease].join(delimiter)}
const mlHost={...ml,LEAN_PATH:[intBuild,peanisRelease,ml.LEAN_PATH].join(delimiter)}
for(const p of aggregatePaths){
 const n=basename(p,'.lean'),pinned=run('git',['-C',main,'show',commit+':'+p])
 assert.equal(sha(original(p)),sha(pinned),'Pinned Int module changed '+p)
 put(intBuild,n+'.lean',pinned)
 const text=await compile(n,intBuild,n.endsWith('Ports')?mlHost:stockHost)
 put(intBuild,n+'.log',text)
 console.log('INT SUPPORT VERIFIED',n)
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
 const out=join(release,outputs,id);mkdirSync(out,{recursive:true})
 const first=bySource.get(records[0].source),comparison=checked(comparisonPath,first.paCertificate.exact_import.comparison_sha256)
 const module=basename(comparisonPath,'.lean')
 const fresh='import '+module+'\nimport Lean.Util.CollectAxioms\nopen Lean Elab Command\nset_option maxHeartbeats 8000000\n'+records.map(r=>{
  const e=bySource.get(r.source),c=e.paCertificate,receipt=JSON.parse(original(c.evidence_path))
  assert.equal(e.paCertificate.exact_import.comparison_sha256,sha(comparison))
  const replay=checked(c.replay_path,receipt.sha256.replay)
  const pa='Replay_'+basename(c.evidence_path,'.json')+'.exportedNegative'
  return freshBlock(e,r.actualSourceTypeAxioms,pa)
 }).join('\n')
 const name='CheckNormalized-'+id+'.lean',freshPath=outputs+'/'+id+'/'+name
 put(intBuild,name,fresh)
 const log=await lean([name],intBuild,mlHost)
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
 console.log('INT VERIFIED',id,records.length,records.map(r=>r.source).join(','))
}
let failed=0
for(const g of selected){try{await processGroup(g)}catch(e){failed++;console.log('INT FAIL',g[0],e.message.slice(-2000))}}
console.log('DONE INT',selected.length,'failed',failed)
if(failed)process.exitCode=1
