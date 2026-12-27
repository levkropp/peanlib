import '../../tools/proofs.mjs';
import '../../tools/signed-codes.mjs';
import {vars,lemma,apply,use,request,neg,eq,le,lt,add,mul,s,have,via,sym,absurd,intro,mp,both,imp,conj,pack,every,gens,intros,exists,ex,witness,gap,cases,congr,obtain,invoke} from '../../tools/calculus.mjs';
import {power as P} from '../../tools/graphs.mjs';
import {signedEq as SE} from '../../tools/signed-codes.mjs';
import {entry} from '../../tools/sequence.mjs';
import {appendParts} from '../../tools/append.mjs';
import {refl,zero,plus,times,timesLt,cancel,convert,eqLE,notLe,notLt,leLt,trans,fromEq,posSucc,strict,weaken,opposite,posPred,ne,change,conflict} from '../../tools/order.mjs';
import {pos,iff} from '../../tools/divisibility.mjs';
import {peelPower,setPower} from '../../tools/power.mjs';
import {powPos} from '../../tools/fact.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [a,b,n,k,x,y,u,w,t,i,j,code,stride,idx,last,newcode,newstride]=vars('a b n k x y u w t i j code stride idx last newcode newstride');
const mono=invoke([k,i,j],[P(a,k,i),P(b,k,j)],le(i,j),[n,u,w],['hyp','hyp'],apply('power_mono_base',[a,b],[weaken(a,b)]));
const bp=leLt(0,a,b,zero(a),'hyp');
const lessMul=leLt(mul(u,a),mul(w,a),mul(w,b),times(u,w,a,a,mono,refl(a)),convert(s(mul(w,a)),mul(w,b),s(mul(a,w)),mul(b,w),timesLt(a,b,w,w,'hyp',powPos(b,n,w,bp),refl(w))));
lemma('cloud_pow_strict_succ',[a,b,n,x,y],[lt(a,b),P(a,s(n),x),P(b,s(n),y)],lt(x,y),
 peelPower(a,n,x,u,peelPower(b,n,y,w,convert(s(x),y,s(mul(u,a)),mul(w,b),lessMul,congr(t,s(t),x,mul(u,a)),sym()))));
const strictBase=(a,b,n,x,y)=>obtain(k,eq(n,s(k)),posPred(n,pos(n)),apply('cloud_pow_strict_succ',[a,b,k,x,y],['hyp',setPower(a,n,s(k),x,'hyp'),setPower(b,n,s(k),y,'hyp')]));
lemma('cloud_nat_pow_inj',[a,b,n,x,y],[neg(eq(n,0)),P(a,n,x),P(b,n,y),eq(x,y)],eq(a,b),
 cases(eq(a,b),lt(a,b),absurd(mp(eq(x,y),ne(x,y,strictBase(a,b,n,x,y)))),
 cases(eq(a,b),lt(b,a),absurd(mp(eq(y,x),ne(y,x,strictBase(b,a,n,y,x)),sym())),eqLE(a,b,notLt(b,a),notLt(a,b)))));
const ap=every([code,stride,idx,last],exists([newcode,newstride],conj(...appendParts(code,stride,idx,last,newcode,newstride))));
const inj=every([a,b,n,x,y],imp(neg(eq(n,0)),imp(P(a,n,x),imp(P(b,n,y),imp(eq(x,y),eq(a,b))))));
lemma('cloud_pow_inj_bundle',[],[],conj(ap,inj),both(gens([code,stride,idx,last],use('beta_append',code,stride,idx,last)),gens([a,b,n,x,y],intros(4,apply('cloud_nat_pow_inj',[a,b,n,x,y])))));
const m=vars('mp mn'),z=vars('zp zn');const E=(a,b)=>SE(...a,...b),A=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],M=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))],NC=k=>[k,0];
const negE=neg(E(m,NC(0))),mag=add(...m);
const magNZ=intro(absurd(mp(E(m,NC(0)),'hyp',have(eq(m[1],0),mp(eq(mag,0),use('sum_eq_zero',...m)),have(eq(m[0],0),mp(eq(add(m[1],m[0]),0),use('sum_eq_zero',m[1],m[0]),via(mag,'ring','hyp')),via(m[0],'ring',0,'hyp',m[1],sym(),'ring'))))));
lemma('cloud_signed_exact_div',[...z,...m],[eq(mul(...m),0),negE],conj(le(0,0),lt(0,mag),E(M(z,m),A(NC(0),M(m,z)))),pack(zero(0),pos(mag,magNZ),'ring'));
const worker=prover([]);try{for(const id of ['cloud_pow_inj_bundle','cloud_signed_exact_div']){const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,8).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));continue}let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000))}while(avail<4500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/classarith5/'+id;saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}finally{await worker.close()}
