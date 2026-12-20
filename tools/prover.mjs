import assert from 'node:assert/strict'
import {mkdirSync,mkdtempSync,writeFileSync,unlinkSync,rmdirSync,existsSync} from 'node:fs'
import {resolve,join} from 'node:path'
import {here,line,run,cli,trialService} from './environment.mjs'
import {link} from './library.mjs'
import {pinTask,tree} from './validate.mjs'
import {checkerPin,leanPin,reportReplay,standaloneSource,serialize} from './records.mjs'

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
  async function verify(task,draft){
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
    const replay=join(dir,'Replay.lean')
    try{
      const taskText=line(task),proofText=line(candidate)
      writeFileSync(inputs[0],proofText,{flag:'wx'})
      writeFileSync(inputs[1],taskText,{flag:'wx'})
      assert.deepEqual(JSON.parse(cli(['check',...inputs])),trial)
      const report=JSON.parse(cli(['verify',...inputs]))
      assert.deepEqual(report.checked,trial)
      const raw=cli(['emit',...inputs])
      assert.ok(raw.endsWith('\nend Replay\n'))
      const src=standaloneSource(raw)
      writeFileSync(replay,src,{flag:'wx'})
      const log=run('lean',[replay],{env:{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''}})
      const evidence=reportReplay('result',taskText,proofText,raw,src,report,log)
      const {peanis,theory,lean,sha256,zeroAxiomDeclarations,ordinaryExportPremise}=evidence
      const summary={ok:true,kernel:true,standalone:true,inputTheory:task[0],theory,
        peanis,lean,sha256,zeroAxiomDeclarations,ordinaryExportPremise,imports:trial.imports}
      return {ok:true,kernel:true,summary,src,taskText,proofText,evidence}
    }finally{
      for(const file of [...inputs,replay])if(existsSync(file))unlinkSync(file)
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
  return {...result.summary,directory:dir}
}
