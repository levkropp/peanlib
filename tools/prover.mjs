import assert from 'node:assert/strict'
import {mkdirSync,mkdtempSync,writeFileSync,readFileSync,realpathSync,unlinkSync,rmdirSync,existsSync} from 'node:fs'
import {resolve,join,relative,isAbsolute,sep} from 'node:path'
import {here,line,run,cli,sha,trialService,hasFastPeanis,fastCLI,assertFastPeanis,preferredCheckedPin,isCheckedPin} from './environment.mjs'
import {link} from './library.mjs'
import {arithmeticSource} from './natural.mjs'
import {pinTask,tree} from './validate.mjs'
import {checkerPin,leanPin,reportReplay,standaloneSource,serialize,expectedLog,checkedSchema} from './records.mjs'

// Private, process-local, single-use handoff. No serialized result, proof
// receipt, existing .olean or caller-supplied token can authorize reuse.
const retainedReplay=new WeakMap()
const stockEnvironment=()=>({...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''})
const sources=result=>({
  'task.json':result.taskText,'proof.json':result.proofText,
  'Replay.lean':result.src,'evidence.json':serialize(result.evidence),
  ...(result.arithmeticSource===undefined?{}:{
    'Arithmetic.lean':result.arithmeticSource,
    'arithmetic.json':JSON.stringify(result.summary.arithmetic,null,2)+'\n'
  })
})
const sourceHashes=result=>Object.fromEntries(Object.entries(sources(result)).map(([name,text])=>[name,sha(text)]))
function compilerVersion(dir){
  return run('lean',['--version'],{cwd:dir,env:stockEnvironment()})
}

// Only a freshly audited result from this process may supply these bytes.
// The directory must be an existing private .work receipt directory. Validate
// its exact task/proof/replay/interpretation/evidence bytes and Lean compiler
// identity before creating any object; a mismatch is a hard error, not a hit.
// The caller still compiles its exact host module and runs its fresh-import
// audit in separate Lean processes.
export function installReplayArtifacts(result,out){
  const entry=retainedReplay.get(result)
  if(!entry)return false
  assert.ok(result.ok&&result.kernel,'Retained replay result changed')
  assert.deepEqual(sourceHashes(result),entry.sources,'Retained replay result changed')
  assert.equal(sha(JSON.stringify(result.summary)),entry.summary,'Retained replay summary changed')
  const dir=realpathSync(resolve(out)),base=realpathSync(here('.work'))
  assert.equal(base,join(realpathSync(here()),'.work'),'Private work directory redirected')
  const path=relative(base,dir)
  assert.ok(path&&path!=='..'&&!path.startsWith('..'+sep)&&!isAbsolute(path),'Retained objects are allowed only in a private .work receipt directory')
  for(const [name,digest] of Object.entries(entry.sources))
    assert.equal(sha(readFileSync(join(dir,name))),digest,'Retained replay source mismatch: '+name)
  // A graph-only receipt has no Arithmetic interpretation. Refuse stray
  // sidecar files in that directory rather than letting a caller mistake
  // unrelated artifacts for a checked arithmetic export.
  if(!Object.hasOwn(entry.sources,'Arithmetic.lean'))for(const name of ['Arithmetic.lean','arithmetic.json','Arithmetic.olean'])
    assert.ok(!existsSync(join(dir,name)),'Unexpected arithmetic sidecar for Replay-only handoff: '+name)
  assert.equal(compilerVersion(dir),entry.compiler,'Retained replay Lean identity mismatch')
  const files=Object.entries(entry.objects),installed=[]
  for(const [name,{bytes,digest}] of files){
    assert.equal(sha(bytes),digest,'Retained object bytes changed: '+name)
    assert.ok(!existsSync(join(dir,name)),'Refusing to replace compiled object: '+name)
  }
  try{
    for(const [name,{bytes}] of files){const file=join(dir,name);writeFileSync(file,bytes,{flag:'wx'});installed.push(file)}
  }catch(e){for(const file of installed)unlinkSync(file);throw e}
  retainedReplay.delete(result)
  return true
}

// A request cannot choose an executable or temporary file path. Every
// candidate goes to the existing Peanis checker. Serve replies never count
// as kernel verification, even for a previously seen formula.
export function prover(rows){
  let worker
  const check=req=>(worker??=trialService()).check(req)
  async function attempt(task,proof){
    const candidate=link(rows,task,[task[0],task[1],proof])
    const trial=await check(candidate)
    if(!trial.ok)return {ok:false,kernel:false,trial}
    assert.equal(trial.theory,'pa')
    assert.deepEqual(trial.issues,[])
    return {ok:true,kernel:false,candidate,trial}
  }
  async function trials(task,proofs){
    pinTask(task)
    assert.ok(Array.isArray(proofs)&&proofs.length>0,'Provide at least one proof')
    tree(proofs)
    const results=[]
    for(const proof of proofs){
      try{
        const {trial}=await attempt(task,proof)
        results.push(trial)
      }catch(e){
        results.push({ok:false,error:e.message})
      }
    }
    return {ok:results.some(r=>r.ok),kernel:false,results}
  }
  async function verify(task,draft,{retainArtifacts=false,receiptMode='auto',checkerRevision}={}){
    assert.equal(typeof retainArtifacts,'boolean','retainArtifacts must be a boolean')
    assert.ok(['auto','legacy','checked'].includes(receiptMode),'Unknown receipt verification mode')
    assert.ok(checkerRevision===undefined||receiptMode==='checked'&&isCheckedPin(checkerRevision),'Explicit checker revision requires checked replay mode')
    const selectedRevision=checkerRevision??preferredCheckedPin()
    if(receiptMode==='checked')assertFastPeanis(selectedRevision)
    const candidate=link(rows,task,draft)
    const trial=await check(candidate)
    if(!trial.ok)return {ok:false,kernel:false,trial}
    assert.equal(trial.theory,'pa')
    checkerPin()
    leanPin()
    const base=here('.work')
    mkdirSync(base,{recursive:true})
    const dir=mkdtempSync(join(base,'verify-'))
    const inputs=[join(dir,'proof.json'),join(dir,'task.json')]
    const replay=join(dir,'Replay.lean'),compiled=join(dir,'Replay.olean'),natural=join(dir,'Arithmetic.lean'),naturalCompiled=join(dir,'Arithmetic.olean')
    try{
      const taskText=line(task),proofText=line(candidate)
      writeFileSync(inputs[0],proofText,{flag:'wx'})
      writeFileSync(inputs[1],taskText,{flag:'wx'})
      // The separately checked trial is compared to the report from the actual
      // task-pinned stock verification. Another identical CLI check would only
      // repeat parsing and the same decision procedure in a new process.
      let report,raw,src
      // Optional exact separate stock checker checkout. Small submissions,
      // unsupported modes and explicit labelled fallback retain legacy provenance.
      if(receiptMode==='checked'||(receiptMode==='auto'&&hasFastPeanis()&&proofText.length>=2048)){
        const config=assertFastPeanis(selectedRevision)
        const fastCommand=config.combined?'verify-emit-checked':'verify-checked'
        const {emittedSource,...fastReport}=JSON.parse(fastCLI([fastCommand,...inputs],0,config.revision))
        assert.deepEqual(fastReport.checked,trial)
        if(config.combined)assert.equal(typeof emittedSource,'string','Missing combined source from successful stock check')
        else assert.equal(emittedSource,undefined,'Unexpected emitted source in separate verification')
        if(fastReport.engine==='certificate-stock'){
          assert.equal(fastReport.receiptSchema,checkedSchema)
          assert.equal(fastReport.emitCommand,'emit-checked')
          report={...fastReport,checkerRevision:config.revision,preflight:trial,
            ...(config.combined?{producerCommand:fastCommand}:{})}
          raw=config.combined?emittedSource:fastCLI(['emit-checked',...inputs],0,config.revision);src=raw
        }else{
          assert.equal(fastReport.receiptSchema,'peanis/legacy/v0','Unsupported fast fallback receipt')
          assert.notEqual(receiptMode,'checked','Recorded checked receipt must be reverified using its own schema')
        }
      }
      if(!report){
        report=JSON.parse(cli(['verify',...inputs]))
        assert.deepEqual(report.checked,trial)
        raw=cli(['emit',...inputs]);src=standaloneSource(raw)
      }
      assert.ok(raw.endsWith('\nend Replay\n'))
      writeFileSync(replay,src,{flag:'wx'})
      const sidecar=arithmeticSource(task)
      const stock=stockEnvironment(),compiler=retainArtifacts?compilerVersion(dir):null
      const args=sidecar||retainArtifacts?['--root=.','-o','Replay.olean','Replay.lean']:['Replay.lean']
      const log=run('lean',args,{cwd:dir,env:stock})
      assert.equal(readFileSync(inputs[0],'utf8'),proofText,'Proof input changed during verification')
      assert.equal(readFileSync(inputs[1],'utf8'),taskText,'Task input changed during verification')
      const evidence=reportReplay('result',taskText,proofText,raw,src,report,log)
      if(sidecar){
        writeFileSync(natural,sidecar.src,{flag:'wx'})
        const arithmeticArgs=retainArtifacts?['--root=.','-o','Arithmetic.olean','Arithmetic.lean']:['Arithmetic.lean']
        const audit=run('lean',arithmeticArgs,{cwd:dir,env:{...stock,LEAN_PATH:dir}})
        assert.equal(audit,expectedLog(sidecar.report.zeroAxiomDeclarations),'Incomplete arithmetic audit')
      }
      const {peanis,theory,lean,sha256,zeroAxiomDeclarations,ordinaryExportPremise}=evidence
      const summary={ok:true,kernel:true,standalone:true,inputTheory:task[0],theory,
        peanis,lean,sha256,zeroAxiomDeclarations,ordinaryExportPremise,imports:trial.imports,
        ...(evidence.receiptSchema?{receiptSchema:evidence.receiptSchema}:{}),
        arithmetic:sidecar?.report??null}
      const result={ok:true,kernel:true,summary,src,taskText,proofText,evidence,arithmeticSource:sidecar?.src}
      if(retainArtifacts){
        const digests=sourceHashes(result)
        assert.equal(digests['task.json'],sha256.task)
        assert.equal(digests['proof.json'],sha256.proof)
        assert.equal(digests['Replay.lean'],sha256.replay)
        if(sidecar)assert.equal(digests['Arithmetic.lean'],sidecar.report.sha256)
        else assert.ok(!Object.hasOwn(digests,'Arithmetic.lean')&&summary.arithmetic===null)
        assert.match(compiler,/^Lean \(version 4\.33\.1,/)
        const objectPaths=[['Replay.olean',compiled],...(sidecar?[['Arithmetic.olean',naturalCompiled]]:[])]
        const objects=Object.fromEntries(objectPaths.map(([name,path])=>{
          const bytes=readFileSync(path)
          assert.ok(bytes.length,'Missing compiled object '+name)
          return [name,{bytes,digest:sha(bytes)}]
        }))
        retainedReplay.set(result,{sources:digests,summary:sha(JSON.stringify(result.summary)),compiler,objects})
      }
      return result
    }finally{
      for(const file of [...inputs,replay,compiled,natural,naturalCompiled])if(existsSync(file))unlinkSync(file)
      rmdirSync(dir)
    }
  }
  return {trials,verify,attempt,close:async()=>{if(worker)await worker.close()}}
}

// Only the local CLI can create a persistent directory. Never merge with
// an existing directory or overwrite a user's original task or draft.
export function saveResult(result,out){
  assert.ok(result.ok&&result.kernel)
  const dir=resolve(out)
  mkdirSync(dir)
  for(const [name,text] of [['task.json',result.taskText],['proof.json',result.proofText],
    ['Replay.lean',result.src],['evidence.json',serialize(result.evidence)]]){
    writeFileSync(join(dir,name),text,{flag:'wx'})
  }
  if(result.arithmeticSource){
    writeFileSync(join(dir,'Arithmetic.lean'),result.arithmeticSource,{flag:'wx'})
    writeFileSync(join(dir,'arithmetic.json'),JSON.stringify(result.summary.arithmetic,null,2)+'\n',{flag:'wx'})
  }
  return {...result.summary,directory:dir}
}
