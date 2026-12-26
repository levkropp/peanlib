import fs from 'node:fs'
import {prover,saveResult} from 'file:///C:/Users/Med/peanlib/tools/prover.mjs'
const req=JSON.parse(fs.readFileSync('.work/signed-factorial-interval-plan/plan.json','utf8'))
const w=prover([])
try{const r=await w.verify([req[0],req[1],'?'],req,{receiptMode:'legacy'})
if(!r.ok){console.log('REJECT',r.trial?.issues,JSON.stringify(r.trial).slice(-3000));process.exitCode=1}
else{saveResult(r,'.work/signed-factorial-interval-result');console.log('PASS',r.evidence.sha256)}
}finally{await w.close()}





