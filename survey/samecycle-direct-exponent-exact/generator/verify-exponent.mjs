import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {prover,saveResult} from './verify-kit/tools/prover.mjs'
const req=JSON.parse(fs.readFileSync('exponent-pa-request.json','utf8'))
const task=[req[0],req[1],'?']
const p=prover(JSON.parse(fs.readFileSync('verify-kit/pa.json','utf8')))
try{
 const result=await p.verify(task,req,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'})
 if(!result.ok){console.log(JSON.stringify(result,null,2));process.exitCode=1}
 else {assert.ok(result.kernel&&result.summary.standalone);console.log(JSON.stringify(saveResult(result,path.resolve('exponent-receipt')),null,2))}
}finally{await p.close()}
