import '../../tools/proofs.mjs';
import {vars,lemma,apply,use,request,neg,eq,le,lt,add,s,have,via,sym,absurd,intro,mp} from '../../tools/calculus.mjs';
import {modEq as M} from '../../tools/graphs.mjs';
import {posPred,posSucc,succLe,convert,ne} from '../../tools/order.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [a,b,p,n]=vars('a b p n');
lemma('cloud_nat_modrefl',[a,b],[],M(a,b,b),use('nat_mod_eq_refl',a,b));
lemma('cloud_zero_ne_one',[],[],neg(eq(0,1)),ne(0,1,posSucc(0)));
lemma('cloud_succ_at_least_two',[a],[neg(eq(a,0))],le(2,s(a)),succLe(1,a,pos(a)));
lemma('cloud_signed_abs_nonzero',[p,n],[neg(eq(add(p,0),add(n,0)))],neg(eq(add(p,n),0)),intro(have(eq(p,0),mp(eq(add(n,p),0),use('sum_eq_zero',n,p),via(add(p,n),'ring','hyp')),have(eq(n,0),mp(eq(add(p,n),0),use('sum_eq_zero',p,n)),absurd(mp(eq(add(p,0),add(n,0)),'hyp',via(p,'ring',0,'hyp',n,sym(),'ring')))))));
const worker=prover([]);try{for(const id of ['cloud_nat_modrefl','cloud_zero_ne_one','cloud_succ_at_least_two','cloud_signed_abs_nonzero']){if(process.env.REMAINING&&!['cloud_succ_at_least_two','cloud_signed_abs_nonzero'].includes(id))continue;const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,4).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));continue}let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000))}while(avail<4500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/classarith/'+id;saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}finally{await worker.close()}
