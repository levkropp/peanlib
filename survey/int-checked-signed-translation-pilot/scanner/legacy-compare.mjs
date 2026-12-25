import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {prover,saveResult} from '../../tools/prover.mjs'
import assert from 'node:assert/strict'
const root=resolve(process.argv[2]),out=resolve(process.argv[3])
const taskText=readFileSync(root+'/task.json','utf8'),proofText=readFileSync(root+'/proof.json','utf8')
const task=JSON.parse(taskText),proof=JSON.parse(proofText)
const worker=prover([])
try{
 const start=Date.now();const result=await worker.verify(task,proof,{receiptMode:'legacy'})
 assert.ok(result.ok&&result.kernel)
 assert.equal(result.taskText,taskText);assert.equal(result.proofText,proofText)
 const elapsed=Date.now()-start
 saveResult(result,out)
 console.log(JSON.stringify({elapsedMs:elapsed,proofBytes:Buffer.byteLength(proofText),replayBytes:Buffer.byteLength(result.src),receiptSchema:result.evidence.receiptSchema??'peanis/legacy/v0',peanis:result.evidence.peanis,lean:result.evidence.lean,sha256:result.evidence.sha256,standalone:result.evidence.standalone}))
}finally{await worker.close()}
