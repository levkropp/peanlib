import assert from 'node:assert/strict'
import {readFileSync,writeFileSync,mkdirSync,mkdtempSync,readdirSync,existsSync,realpathSync} from 'node:fs'
import {join,resolve,basename,delimiter} from 'node:path'
import {spawnSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {fileURLToPath,pathToFileURL} from 'node:url'

// Trusted caller supplies independently authorized receipt and case metadata.
// This opt-in helper uses official stock Lean only; it never credits a source
// ledger or replaces producer verification. Unsupported syntax/mode throws.
const INC=readFileSync(new URL('./GroupedAudit.lean.inc',import.meta.url),'utf8')
const live=new WeakMap()
const sha=b=>createHash('sha256').update(b).digest('hex')
const norm=s=>s.replaceAll('\r\n','\n').trim()
const stripPath=s=>norm(s).replace(/^.*?[\\/]([^\\/\n]+\.lean:)/gm,'$1')
const nre=/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/
const modre=/^[A-Za-z_][A-Za-z0-9_]*$/
const named=s=>assert.ok(typeof s==='string'&&nre.test(s),'Unsupported Lean declaration name '+s)
const q=s=>JSON.stringify(s)
const digest=f=>sha(readFileSync(f))
const manifest=d=>{const entries=readdirSync(d,{withFileTypes:true});assert.ok(entries.every(x=>x.isFile()),'Unexpected nonregular support entry');return Object.fromEntries(entries.map(x=>[x.name,digest(join(d,x.name))]).sort(([a],[b])=>a.localeCompare(b)))}
const equal=(a,b,m)=>assert.deepEqual(a,b,m)
const write=(f,b)=>writeFileSync(f,b,{flag:'wx'})
function run(exe,args,cwd,env){
  const before=performance.now(),p=spawnSync(exe,args,{cwd,env,encoding:'utf8',timeout:240000,maxBuffer:8*1024*1024})
  assert.equal(p.status,0,p.error?.message??(p.stdout+'\n'+p.stderr))
  assert.equal(p.stderr,'','Unexpected stock stderr')
  return {stdout:p.stdout.replaceAll('\r\n','\n'),s:(performance.now()-before)/1000}
}
function sourceFile(file,expected){
  assert.equal(typeof expected,'string');const b=readFileSync(file)
  assert.equal(sha(b),expected,'Authorized source bytes changed: '+file)
  return b
}
export function validateCases(authority,cases){
  assert.ok(Array.isArray(authority)&&authority.length>0&&Array.isArray(cases))
  const check=x=>{
    named(x.source);named(x.proof);named(x.sourceModule);assert.ok(x.sourceModule.startsWith('Mathlib.'),'Source module must belong to pinned Mathlib')
    assert.notEqual(x.source,x.proof,'Source cannot be its saved proof')
    assert.ok(Array.isArray(x.rawDeps)&&x.rawDeps.every(a=>typeof a==='string'&&nre.test(a))&&new Set(x.rawDeps).size===x.rawDeps.length)
    assert.equal(x.mode,x.rawDeps.length?'normalized':'raw','Invalid raw/normalized mode')
  }
  for(const x of authority)check(x)
  for(const x of cases)check(x)
  for(const arr of [authority,cases]){
    assert.equal(new Set(arr.map(x=>x.source)).size,arr.length,'Duplicate source')
    assert.equal(new Set(arr.map(x=>x.proof)).size,arr.length,'Duplicate saved proof')
  }
  const spec=x=>({source:x.source,proof:x.proof,sourceModule:x.sourceModule,mode:x.mode,rawDeps:x.rawDeps})
  equal(cases.map(spec),authority.map(spec),'Case selection does not match authoritative sources and types')
  for(const x of cases){
    assert.equal(sha(x.body),x.bodySHA256,'Authorized theorem source block changed')
    // Conservative plain proof block only. In particular no arbitrary
    // metaprogram/initialization commands can alter a fresh audit process.
    assert.ok(typeof x.body==='string'&&!/^\s*(?:run_cmd|#|import|prelude|set_option|initialize|builtin_initialize|unsafe|axiom|opaque|constant|def|macro|syntax|elab|instance|attribute)\b/m.test(x.body),'Unsupported custom command in proof block')
    assert.ok(!/\b(?:sorry|admit)\b/.test(x.body),'Admitted proof forbidden')
  }
}
const freshInc=INC.replaceAll('Peanlib.GroupAudit','Peanlib.GroupAuditFresh')
const boundModules=(modules,mode)=>modules.map(m=>'run_cmd liftTermElabM do\n  Peanlib.GroupAudit'+(mode==='port'?'':'Fresh')+'.boundModule '+q('PEANLIB_GROUP_BASELINE')+' '+q(m)+'\n').join('')
function auditCommand(c,index,mode,all){
  return 'run_cmd liftTermElabM do\n  Peanlib.GroupAudit'+(mode==='port'?'':'Fresh')+'.audit '+q(c.source)+' '+q(c.proof)+' '+q(c.sourceModule)+' '+q(mode)+' #['+c.rawDeps.map(q).join(', ')+'] ['+all.map(x=>q(x.source)).join(', ')+'] '+index+'\n#print axioms '+c.proof+'\n'
}
function expected(c){return JSON.stringify([c.source,c.rawDeps])+'\n\''+c.proof+'\' does not depend on any axioms\n'}
export function renderAudit(cases,mode){
  assert.ok(['raw','normalized'].includes(mode))
  assert.ok(cases.every(c=>c.mode===mode),'Fresh raw/normalized mix forbidden')
  for(const c of cases){named(c.source);named(c.proof);named(c.sourceModule);assert.ok(Array.isArray(c.rawDeps)&&c.rawDeps.every(a=>typeof a==='string'&&nre.test(a)))}
  return 'import GroupedExactPort\nimport Lean.Util.CollectAxioms\n'+freshInc+'\n'+cases.map((c,i)=>auditCommand(c,i,mode,cases)).join('\n')
}
export async function prepareStockAuthority({repo,work,receipt,supports,authority,cases}){
  validateCases(authority,cases)
  const realRepo=realpathSync(repo),workDir=realpathSync(work)
  const d=mkdtempSync(join(workDir,'stock-group-'))
  const {checkout,environment}=await import(pathToFileURL(join(realRepo,'survey','workspace.mjs')).href)
  const mathroot=checkout(),mathlibLib=realpathSync(join(mathroot,'.lake','build','lib','lean'))
  const mathlib={...environment(mathroot,false),ELAN_TOOLCHAIN:'leanprover/lean4:v4.33.1'}
  const empty={...process.env,ELAN_TOOLCHAIN:'leanprover/lean4:v4.33.1',LEAN_PATH:'',LEAN_SRC_PATH:''}
  const exe=resolve(run('elan',['which','lean'],d,empty).stdout.trim())
  const leanVersion=run(exe,['--version'],d,empty).stdout.trim()
  assert.match(leanVersion,/^Lean \(version 4\.33\.1,/)
  assert.match(leanVersion,/commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release\)/)
  const exeSHA=digest(exe),inputs={}
  for(const name of ['task.json','proof.json','Replay.lean','evidence.json']){
    const entry=receipt.files[name];assert.ok(entry,'Missing receipt authority '+name)
    const b=sourceFile(entry.path,entry.sha256)
    write(join(d,name),b);inputs[name]=entry.sha256
  }
  const rec=JSON.parse(readFileSync(join(d,'evidence.json'),'utf8'))
  assert.equal(rec.peanis,receipt.checkerRevision)
  assert.ok(['5ec2bb3e7d589dc418d246a1c425bdadf5f21fb0','0635186e36a48abecdb8b6631ecef31db10b353a'].includes(rec.peanis),'Unsupported checked receipt pin')
  assert.equal(rec.receiptSchema,'peanis/checked-pa/v1')
  const v=rec.verification;assert.ok(v.ok&&v.kernel&&v.verifiedBool&&v.taskPinned)
  assert.equal(v.engine,'certificate-stock');assert.equal(v.receiptSchema,rec.receiptSchema)
  equal(v.checked.issues,[]);equal(v.normalizedGoal,v.checked.goal)
  assert.equal(v.stderr,'');assert.equal(v.emitCommand,'emit-checked')
  assert.equal(v.stdout.replaceAll('\r\n','\n'),rec.standalone.replaceAll('\r\n','\n'))
  equal([...rec.zeroAxiomDeclarations].sort(),['Replay.exported','Replay.exportedNegative','Replay.paConsistent','Replay.paProof','Replay.paSound','Replay.verified'].sort())
  assert.equal(rec.lean,'4.33.1');assert.equal(rec.theory,'pa')
  equal([rec.sha256.task,rec.sha256.proof,rec.sha256.replay],[inputs['task.json'],inputs['proof.json'],inputs['Replay.lean']],'Receipt input lineage mismatch')
  const expectedReplay=rec.standalone.replaceAll('\r\n','\n')
  const p=run(exe,['-M','3072','--root=.','-o','Replay.olean','Replay.lean'],d,empty)
  assert.equal(p.stdout,expectedReplay,'Independent portable Replay axiom log mismatch')
  write(join(d,'Replay.log'),p.stdout)
  const modules=['Replay'],stages={Replay:p.s}
  const hostEnv={...mathlib,LEAN_PATH:d+delimiter+mathlib.LEAN_PATH}
  for(const s of supports){
    assert.ok(modre.test(s.module)&&!modules.includes(s.module),'Duplicate/unsupported support module')
    assert.equal(basename(s.file),s.module+'.lean','Support file/module mismatch')
    const src=sourceFile(s.file,s.sha256)
    write(join(d,s.module+'.lean'),src)
    const r=run(exe,['-M','3072','--root=.','-o',s.module+'.olean',s.module+'.lean'],d,hostEnv)
    if(s.expectedLog!==undefined)assert.equal(stripPath(r.stdout),stripPath(s.expectedLog),'Support audit changed')
    write(join(d,s.module+'.log'),r.stdout)
    modules.push(s.module);stages[s.module]=r.s
  }
  const bound=manifest(d),token=Object.freeze({})
  live.set(token,{d,bound,authority:structuredClone(authority),cases:structuredClone(cases),modules,exe,exeSHA,leanVersion,mathlib,mathlibLib,stages})
  return token
}
export function runCheckedGroups(token,{mode='grouped'}={}){
  const data=live.get(token);assert.ok(data,'Foreign or expired stock support authority')
  assert.ok(['grouped','individual'].includes(mode))
  const {d,bound,authority,cases,modules,exe,exeSHA,leanVersion,mathlib,mathlibLib,stages}=data
  validateCases(authority,cases)
  // Explicit individual fallback uses the *same* stock gates, not weaker
  // checks. Grouped-mode failure never silently returns an individual pass.
  const batches=mode==='grouped'?[cases]:cases.map(c=>[c])
  const results=[]
  for(const batch of batches){
    const t=performance.now()
    equal(manifest(d),bound,'Stock support handoff bytes changed')
    assert.equal(digest(exe),exeSHA,'Stock compiler binary changed')
    const dir=mkdtempSync(join(resolve(d,'..'),'audit-'))
    const hostEnv={...mathlib,PEANLIB_GROUP_BASELINE:d,PEANLIB_GROUP_PORT:dir,PEANLIB_GROUP_MATHLIB:mathlibLib,LEAN_PATH:dir+delimiter+d+delimiter+mathlib.LEAN_PATH}
    const port=modules.map(m=>'import '+m).join('\n')+'\nimport Lean.Util.CollectAxioms\n'+batch.map(x=>x.body).join('\n')+'\n'+INC+'\n'+boundModules(modules,'port')+'\n'+batch.map((c,i)=>auditCommand(c,i,'port',cases)).join('\n')
    write(join(dir,'GroupedExactPort.lean'),port)
    const portRun=run(exe,['-M','3072','--root=.','-o','GroupedExactPort.olean','GroupedExactPort.lean'],dir,hostEnv)
    assert.equal(portRun.stdout,batch.map(expected).join(''),'Exact port output mismatch')
    write(join(dir,'GroupedExactPort.log'),portRun.stdout)
    const portBound=manifest(dir)
    const fresh=[]
    for(const kind of ['raw','normalized']){
      const select=batch.filter(c=>c.mode===kind);if(!select.length)continue
      // All original sources are forbidden transitively, including other
      // targets in the full batch; raw and normalized checked separately.
      const text='import GroupedExactPort\nimport Lean.Util.CollectAxioms\n'+freshInc+'\n'+boundModules(modules,'fresh')+'\n'+select.map((c,i)=>auditCommand(c,i,kind,cases)).join('\n')
      const name=kind==='raw'?'GroupedExactFreshRaw':'GroupedExactFreshNormalized'
      write(join(dir,name+'.lean'),text)
      const r=run(exe,['-M','3072',name+'.lean'],dir,hostEnv)
      assert.equal(r.stdout,select.map(expected).join(''),'Independent exact fresh audit mismatch')
      write(join(dir,name+'.log'),r.stdout)
      for(const [k,h] of Object.entries(portBound))assert.equal(digest(join(dir,k)),h,'Saved port artifact changed')
      fresh.push({mode:kind,s:r.s,sourceSHA256:sha(text),cases:select.map(c=>({source:c.source,proof:c.proof,rawDeps:c.rawDeps}))})
    }
    equal(manifest(d),bound,'Stock support handoff bytes changed after audit')
    assert.equal(run(exe,['--version'],dir,{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}).stdout.trim(),leanVersion)
    assert.equal(digest(exe),exeSHA)
    results.push({directory:dir,baselineDirectory:d,mathlibLib,mode,portSeconds:portRun.s,portSHA256:sha(port),fresh,wallSeconds:(performance.now()-t)/1000,baselineStages:stages})
  }
  return results
}
