import fs from 'node:fs'
import path from 'node:path'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
import {prover,saveResult} from '../tools/prover.mjs'
const [id, input, out, mode='checked']=process.argv.slice(2)
const sha=x=>createHash('sha256').update(x).digest('hex')
const taskText=fs.readFileSync(path.join(input,'task.json')),proofText=fs.readFileSync(path.join(input,'proof.json'))
const task=JSON.parse(taskText),proof=JSON.parse(proofText)
const pin='0635186e36a48abecdb8b6631ecef31db10b353a'
const w=prover([])
try{
 const start=Date.now(); const result=await w.verify(task,proof,mode==='checked'?{receiptMode:'checked',checkerRevision:pin}:{receiptMode:'legacy'})
 assert.ok(result.ok&&result.kernel,id+' official stock verification failed')
 if(fs.existsSync(out)){assert.equal(fs.readdirSync(out).length,0,"Refuse existing receipt directory");fs.rmdirSync(out)}
 saveResult(result,out)
 assert.equal(sha(fs.readFileSync(path.join(out,'task.json'))),sha(taskText))
 assert.equal(sha(fs.readFileSync(path.join(out,'proof.json'))),sha(proofText))
 const e=JSON.parse(fs.readFileSync(path.join(out,'evidence.json')))
 assert.equal(e.zeroAxiomDeclarations.length,6)
 console.log('VERIFIED',id,mode,Date.now()-start,e.sha256)
}finally{await w.close()}
