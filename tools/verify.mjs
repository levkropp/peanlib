import assert from 'node:assert/strict'
import {execFile} from 'node:child_process'
import {promisify} from 'node:util'
import {mkdtempSync,mkdirSync,rmdirSync,unlinkSync,writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {root,peanis,exe,here,read,json,save,trialSession,assertFastPeanis,artifactStorage,readArtifactBytes} from './environment.mjs'
import {standaloneSource,checkerPin,leanPin,receipt,readPair,paths,inspect,names,inventory,serialize,checkedSchema,assertReceiptRevision} from './records.mjs'
import {request} from './proofs.mjs'

const args=process.argv.slice(2)
const refresh=args[0]==='--refresh',standalone=args[0]==='--standalone'
if(refresh||standalone)args.shift()
const jobs=args[0]==='--jobs'?Number(args.splice(0,2)[1]):1
assert.ok(Number.isSafeInteger(jobs)&&jobs>=1&&jobs<=16,'Use --jobs 1..16')
const ids=args.length?args:names()
assert.ok(ids.length&&new Set(ids).size===ids.length)
ids.forEach(paths)
leanPin()
const execute=promisify(execFile)
async function call(cmd,args,cwd,env){
  const {stdout,stderr}=await execute(cmd,args,{encoding:'utf8',cwd,env,
    windowsHide:true,timeout:1800000,maxBuffer:256<<20})
  assert.equal(stderr,'')
  return stdout.replaceAll('\r\n','\n')
}
const checkCLI=args=>call(exe,args,peanis,process.env)
const stock=path=>call('lean',[path],root,{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''})
async function verify(id,trial,tmp){
  const {task,proof,evidence,replay}=paths(id)
  if(standalone){
    assert.equal(await stock(replay),receipt(id).standalone)
    console.log(id,'standalone ✓')
    return
  }
  const original=[read(task),read(proof)]
  // The serve-stream trial is compared to the task-pinned verified report.
  // Do not duplicate the exact same decision procedure in a check subprocess.
  const recorded=json(evidence);assertReceiptRevision(recorded,id)
  const checked=recorded.receiptSchema===checkedSchema
  const materialized=artifactStorage.entry(proof)?here(tmp,id+'.proof.json'):null
  if(materialized)writeFileSync(materialized,readArtifactBytes(proof,recorded.sha256.proof),{flag:'wx',mode:0o600})
  const pins=[materialized??here(proof),here(task)]
  try {
  let report,raw
  if(checked){
    const config=assertFastPeanis(recorded.peanis),command=config.combined?'verify-emit-checked':'verify-checked'
    const {emittedSource,...v}=JSON.parse(await call(config.exe,[command,...pins],config.cwd,process.env))
    assert.equal(v.engine,'certificate-stock');assert.equal(v.receiptSchema,checkedSchema)
    report={...v,checkerRevision:config.revision,preflight:trial,...(config.combined?{producerCommand:command}:{})}
    if(config.combined){assert.equal(typeof emittedSource,'string','Missing independently checked emitted source');raw=emittedSource}
    else {assert.equal(emittedSource,undefined);raw=await call(config.exe,['emit-checked',...pins],config.cwd,process.env)}
  }else{
    report=JSON.parse(await checkCLI(['verify',...pins]))
    raw=await checkCLI(['emit',...pins])
  }
  assert.deepEqual(report.checked,trial)
  assert.ok(raw.endsWith('\nend Replay\n'))
  const src=checked?raw:standaloneSource(raw),path=join(tmp,id+'.lean')
  save(path,src)
  let log
  try{log=await stock(path)}finally{unlinkSync(here(path))}
  assert.deepEqual([read(task),read(proof)],original,id+' input changed during verification')
  const result=inspect(id,raw,src,report,log)
  if(refresh){save(replay,src);save(evidence,serialize(result))}
  assert.equal(read(replay),src,id+' stale replay')
  assert.deepEqual(receipt(id),result)
  console.log(id+' ✓ PA → PA, pinned, kernel, standalone, '+result.zeroAxiomDeclarations.length+' declarations with zero axioms')
  }finally{if(materialized)unlinkSync(materialized)}
}

// Keep one ordered serve stream. Only independent pinned CLI checks and
// standalone Lean processes run concurrently.
async function batches(check,tmp){
  for(let offset=0;offset<ids.length;offset+=jobs){
    const work=[]
    for(const id of ids.slice(offset,offset+jobs)){
      let trial
      if(!standalone){
        const submission=readPair(id)
        assert.deepEqual(submission,request(id),id+' does not match the generator')
        trial=await check(submission)
        assert.ok(trial.ok&&trial.theory==='pa'&&trial.issues.length===0,id)
      }
      work.push([id,trial])
    }
    const results=await Promise.allSettled(work.map(([id,r])=>verify(id,r,tmp)))
    const failed=results.find(r=>r.status==='rejected')
    if(failed)throw failed.reason
  }
}
if(standalone)await batches()
else{
  checkerPin()
  mkdirSync(here('.work'),{recursive:true})
  const dir=mkdtempSync(here('.work','batch-'))
  const tmp=dir.slice(root.length)
  try{await trialSession(check=>batches(check,tmp))}finally{rmdirSync(dir)}
}
if(!args.length)inventory()
