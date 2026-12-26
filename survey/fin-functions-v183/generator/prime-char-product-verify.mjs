import fs from 'node:fs'
import {prover,saveResult} from 'file:///C:/Users/Med/peanlib/tools/prover.mjs'
const req=JSON.parse(fs.readFileSync('.work/prime-char-product-plan/plan.json','utf8'))
const w=prover([])
try{const r=await w.verify([req[0],req[1],'?'],req,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'})
if(!r.ok){fs.writeFileSync('.work/prime-char-product-plan/issues.json',JSON.stringify(r.trial?.issues,null,2));console.log('REJECT',r.trial?.issues?.length,JSON.stringify(r.trial?.issues?.[0]?.goal),JSON.stringify(r.trial?.issues?.[0]?.context?.slice(0,4)));process.exitCode=1}
else{saveResult(r,'.work/prime-char-product-result');console.log('PASS',r.evidence.sha256)}
}finally{await w.close()}





