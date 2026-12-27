import fs from 'node:fs';import {prover,saveResult} from './tools/prover.mjs';
const [plan,out]=process.argv.slice(2);
const req=JSON.parse(fs.readFileSync(plan,'utf8'));const w=prover([]);
try{const r=await w.verify([req[0],req[1],'?'],req,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log('REJECT',JSON.stringify((r.trial?.issues??[]).map(x=>({reason:x.reason,path:x.path,goal:JSON.stringify(x.goal).slice(0,180)}))));process.exitCode=1}else{saveResult(r,out);console.log('PASS',r.evidence.sha256)}}finally{await w.close()}
