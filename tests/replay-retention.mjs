import assert from 'node:assert/strict'
import {existsSync,mkdirSync,mkdtempSync,readFileSync,writeFileSync,unlinkSync} from 'node:fs'
import {join,delimiter} from 'node:path'
import {here,read,json,run} from '../tools/environment.mjs'
import {prover,saveResult,installReplayArtifacts} from '../tools/prover.mjs'
import {expectedLog} from '../tools/records.mjs'
import {checkout,environment} from '../survey/workspace.mjs'

// Stable, already published finite-logical source receipt and exact host audit.
// All new objects remain private under .work. Default test uses stock Lean;
// --mathlib additionally runs the unchanged exact host + fresh-import audit.
const flags=new Set(process.argv.slice(2))
assert.ok([...flags].every(x=>['--mathlib','--lean-path','--replay-only'].includes(x)))
const replayOnly=flags.has('--replay-only')
const withMathlib=flags.has('--mathlib')
const mathlib=withMathlib?environment(checkout(),flags.has('--lean-path')):null
const fixture=replayOnly?'survey/finite-data/list-sums/scope_list_sum_const':'survey/fin-logical/evidence/logic_0162de14ed184e29'
const task=json(fixture+'/task.json'),draft=json(fixture+'/proof.json')
const worker=prover([]),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}
mkdirSync(here('.work'),{recursive:true})
const dir=mkdtempSync(here('.work','replay-retention-')),objects=replayOnly?['Replay.olean']:['Replay.olean','Arithmetic.olean']
const times=[]
function lean(args,cwd,env=stock){return run('lean',args,{cwd,env})}
function absent(p){for(const f of objects)assert.ok(!existsSync(join(p,f)),f)}
function fresh(p,result){
 const declarations=[...result.evidence.zeroAxiomDeclarations,...(result.summary.arithmetic?.zeroAxiomDeclarations??[])]
 writeFileSync(join(p,'FreshArithmetic.lean'),'import '+(replayOnly?'Replay':'Arithmetic')+'\n'+declarations.map(n=>'#print axioms '+n+'\n').join(''))
 assert.equal(lean(['FreshArithmetic.lean'],p,{...stock,LEAN_PATH:p}),expectedLog(declarations))
}
function exact(p){
 if(!mathlib)return
 const env={...mathlib,LEAN_PATH:[p,mathlib.LEAN_PATH].join(delimiter)},files=replayOnly?['FiniteExact.lean','CheckFiniteExact.lean']:['FinExact.lean','CheckFinExact.lean']
 for(const f of files)writeFileSync(join(p,f),read(fixture+'/'+f))
 for(const [name,args] of [[files[0],['--root=.','-o',files[0].replace(/\.lean$/,'.olean'),files[0]]],[files[1],[files[1]]]]){
  const declarations=[...read(fixture+'/'+name).matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1])
  assert.ok(declarations.length)
  const log=lean(args,p,env)
  assert.equal(log,replayOnly&&name===files[1]?read(fixture+'/ExactImport.log'):expectedLog(declarations))
 }
}
try{
 let baseline
 for(const retained of [false,true]){
  const p=join(dir,retained?'retained':'baseline'),t0=performance.now()
  const result=await worker.verify(task,draft,{retainArtifacts:retained})
  assert.ok(result.ok&&result.kernel&&result.summary.standalone)
  assert.equal(Boolean(result.arithmeticSource),!replayOnly)
  if(replayOnly)assert.equal(result.summary.arithmetic,null)
  if(baseline)assert.deepEqual(result,baseline,'Object retention changed proof evidence')
  else baseline=result
  saveResult(result,p);absent(p)
  const t1=performance.now()
  if(!retained){
   assert.equal(installReplayArtifacts(result,p),false)
   assert.equal(lean(['--root=.','-o','Replay.olean','Replay.lean'],p),result.evidence.standalone)
   if(!replayOnly)assert.equal(lean(['--root=.','-o','Arithmetic.olean','Arithmetic.lean'],p,{...stock,LEAN_PATH:p}),expectedLog(result.summary.arithmetic.zeroAxiomDeclarations))
  }else{
   // A serialized/fake/copy result cannot access a freshly audited object.
   assert.equal(installReplayArtifacts(structuredClone(result),p),false)
   const originalResultSource=result.src
   result.src+='\n'
   assert.throws(()=>installReplayArtifacts(result,p),/Retained replay result changed/)
   result.src=originalResultSource
   const originalSummary=result.summary.theory
   result.summary.theory='aca0'
   assert.throws(()=>installReplayArtifacts(result,p),/Retained replay summary changed/)
   result.summary.theory=originalSummary
   assert.throws(()=>installReplayArtifacts(result,here()),/private .work receipt directory/)
   // Any mismatch in exact evidence/source/metadata bytes is a hard reject,
   // before writing either object. Restore the fixture for the valid handoff.
   for(const f of ['task.json','proof.json','Replay.lean','evidence.json',...(replayOnly?[]:['Arithmetic.lean','arithmetic.json'])]){
    const file=join(p,f),original=readFileSync(file)
    writeFileSync(file,Buffer.concat([original,Buffer.from('\n')]))
    assert.throws(()=>installReplayArtifacts(result,p),e=>e.message.includes('Retained replay source mismatch: '+f))
    absent(p);writeFileSync(file,original)
   }
   const object=join(p,objects[0])
   writeFileSync(object,'not a Lean object')
   assert.throws(()=>installReplayArtifacts(result,p),/Refusing to replace compiled object/)
   assert.equal(readFileSync(object,'utf8'),'not a Lean object')
   if(!replayOnly)assert.ok(!existsSync(join(p,objects[1])))
   unlinkSync(object)
   if(replayOnly){
    for(const name of ['Arithmetic.lean','arithmetic.json','Arithmetic.olean']){
     const file=join(p,name);writeFileSync(file,'unexpected')
     assert.throws(()=>installReplayArtifacts(result,p),/Unexpected arithmetic sidecar/)
     absent(p);unlinkSync(file)
    }
   }
   // Time the valid handoff separately from adversarial regression setup.
   const t=performance.now()
   assert.equal(installReplayArtifacts(result,p),true)
   const elapsed=performance.now()-t
   assert.equal(installReplayArtifacts(result,p),false,'Retention is single-use')
   for(const f of objects)assert.ok(existsSync(join(p,f)),f)
   if(replayOnly)for(const f of ['Arithmetic.lean','arithmetic.json','Arithmetic.olean'])assert.ok(!existsSync(join(p,f)),f)
   const t2=performance.now()
   exact(p);const t3=performance.now();fresh(p,result);const t4=performance.now()
   times.push({mode:'retained',verifyMs:t1-t0,handoffMs:elapsed,exactAndFreshMathlibMs:t3-t2,freshStockMs:t4-t3})
   continue
  }
  const t2=performance.now();exact(p);const t3=performance.now();fresh(p,result);const t4=performance.now()
  times.push({mode:'baseline',verifyMs:t1-t0,handoffMs:t2-t1,exactAndFreshMathlibMs:t3-t2,freshStockMs:t4-t3})
 }
 assert.deepEqual(times.map(r=>r.mode),['baseline','retained'])
 console.log(JSON.stringify({verified:true,fixture,mathlib:withMathlib,times}))
 console.log('Replay retention preserves exact evidence, rejects modified sources and copied results, never replaces existing objects, and re-imports in a fresh Lean process.')
}finally{await worker.close()}
