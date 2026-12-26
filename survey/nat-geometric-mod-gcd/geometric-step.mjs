import {vars,add,mul,eq,lemma,request} from '../../tools/calculus.mjs'
import {json,here} from '../../tools/environment.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
const [u,v]=vars('u v')
lemma('scope_geometric_sub_one_step',[u,v],[],eq(mul(add(u,1),add(v,1)),add(add(mul(add(v,1),u),v),1)),'ring')
const req=request('scope_geometric_sub_one_step'),worker=prover(json('pa.json')),out=here('.work/int-prime-reuse/geometric-step-proof')
try{const r=await worker.verify([req[0],req[1],'?'],req);console.log(r.ok,r.kernel,r.trial?.issues);if(!r.ok||!r.kernel)process.exitCode=1;else saveResult(r,out)}finally{await worker.close()}
