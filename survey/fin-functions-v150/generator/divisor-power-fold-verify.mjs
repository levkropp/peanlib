import fs from 'node:fs'
import {prover,saveResult} from '../../../tools/prover.mjs'
const req=JSON.parse(fs.readFileSync('.work/divisor-power-fold-build/plan.json','utf8'))
const w=prover([])
try{const r=await w.verify([req[0],req[1],'?'],req,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'})
if(!r.ok){console.log('REJECT',r.trial?.issues,JSON.stringify(r.trial).slice(-3000));process.exitCode=1}
else{saveResult(r,'.work/divisor-power-fold-checked');console.log('PASS',r.evidence.sha256)}
}finally{await w.close()}



