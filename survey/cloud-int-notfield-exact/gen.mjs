import '../../tools/proofs.mjs';
import '../../tools/signed-codes.mjs';
import {vars,lemma,apply,use,request,neg,eq,le,lt,add,mul,s,have,via,sym,absurd,intro,mp,both,imp,conj,every,gens,intros,exists,ex,witness,gap,cases,congr,obtain,pack} from '../../tools/calculus.mjs';
import {signedEq as SE} from '../../tools/signed-codes.mjs';
import {refl,zero,plus,times,timesLt,cancel,convert,eqLE,notLe,notLt,leLt,trans,fromEq,posSucc,strict,weaken,opposite,posPred,ne,change,conflict} from '../../tools/order.mjs';
import {pos,iff} from '../../tools/divisibility.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [p,n,a,b,k]=vars('p n a b k');
const NC=k=>[k,0],E=(a,b)=>SE(...a,...b),M=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))];
const X=[p,n];
const H=E(M(NC(2),X),NC(1));
lemma('cloud_signed_two_no_inverse',[p,n],[],neg(H),intro(absurd(mp(eq(mul(2,p),add(mul(2,n),1)),use('nat_two_mul_ne_two_mul_add_one',n,p),via(add(M(NC(2),X)[0],0),'ring',add(M(NC(2),X)[1],1),'hyp','ring')))));
lemma('cloud_int_notfield',[],[],conj(neg(eq(0,2)),every([p,n],neg(H))),both(ne(0,2,posSucc(1)),gens([p,n],use('cloud_signed_two_no_inverse',p,n))));
lemma('cloud_nat_square_gap',[a,b],[],iff(le(a,b),ex(k,eq(b,add(a,mul(k,mul(1,1)))))),both(intro(gap(k,a,b,witness(k,via(add(a,k),sym(),'ring')))),intro(obtain(k,eq(b,add(a,mul(k,mul(1,1)))),'hyp',witness(k,via(add(a,mul(k,mul(1,1))),'ring',sym()))))));
lemma('cloud_nat_closure_one',[a],[],ex(k,eq(a,mul(k,1))),witness(a,'ring'));
const worker=prover([]);try{for(const id of ['cloud_int_notfield','cloud_nat_square_gap','cloud_nat_closure_one']){const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,8).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));continue}let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000))}while(avail<4500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/classarith6/'+id;saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}finally{await worker.close()}
