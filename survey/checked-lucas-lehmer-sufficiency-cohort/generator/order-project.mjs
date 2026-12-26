import fs from 'node:fs';
import {lemma,request,right} from '../../tools/calculus.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const bundle=JSON.parse(fs.readFileSync('.work/lucas-lehmer-pa151/order/task.json','utf8'))[1];
let t=bundle,p='hyp';while(t[0]==='and'){p=right(t[1],p);t=t[2]}
const final=JSON.parse(fs.readFileSync('.work/lucas-lehmer-pa151/final/task.json','utf8'))[1];
if(JSON.stringify(t)!==JSON.stringify(final[2][1]))throw Error('actual exact-order terminal premise mismatch');
lemma('scope_ll_order_projection',[],[bundle],t,p);
const proof=request('scope_ll_order_projection'),task=['pa',proof[1],'?'];const w=prover([]);try{const r=await w.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues);process.exitCode=1}else{saveResult(r,'.work/lucas-lehmer-pa151/order-project');console.log('checked',r.evidence.sha256.task)}}finally{await w.close()}
