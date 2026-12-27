import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,every,gens,intro,intros,pack,lemma,apply,use,cases,mp,via,sym,congr,request} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,strict,notLe,notLt,plus,plusLt,times,timesLt,convert,eqLE,unsucc,cancel,cancelLt,cancelMulLt} from '../../tools/order.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {leMul} from '../../tools/adjust.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [g,e,d,L,R,bp,bn,fp,fn,r,k,t]=vars('gap e d left right bp bn fp fn remainder scale t');
const gp=leLt(g,mul(g,e),d,leMul(g,e),'hyp');
const distHs=[lt(0,e),lt(mul(g,e),d),imp(eq(g,0),eq(e,d)),le(L,add(R,g)),le(R,add(L,g))];
const denBound=cases(le(e,d),eq(g,0),fromEq(e,d,mp(eq(g,0),'hyp')),weaken(e,d,leLt(e,mul(g,e),d,convert(e,mul(g,e),e,mul(e,g),leMul(e,g,pos(g))),'hyp')));
lemma('scope_approx_distance',[g,e,d,L,R],distHs,conj(le(e,d),lt(L,add(R,d)),lt(R,add(L,d))),
 pack(denBound,leLt(L,add(R,g),add(R,d),'hyp',convert(s(add(R,g)),add(R,d),s(add(g,R)),add(d,R),plusLt(g,d,R,R,gp,refl(R)))),leLt(R,add(L,g),add(L,d),'hyp',convert(s(add(L,g)),add(L,d),s(add(g,L)),add(d,L),plusLt(g,d,L,L,gp,refl(L))))));
const A=add(bp,fn), B=add(bn,fp),B1=add(B,1),B2=s(B1);
const roundHs=[lt(r,d),lt(mul(A,d),add(mul(B1,d),r))];
const cap=convert(s(add(mul(B1,d),r)),mul(B2,d),s(add(r,mul(B1,d))),add(d,mul(B1,d)),plusLt(r,d,mul(B1,d),mul(B1,d),'hyp',refl(mul(B1,d))));
lemma('scope_approx_round',[bp,bn,fp,fn,d,r],roundHs,le(A,B1),unsucc(A,B1,cancelMulLt(A,B2,d,ltLe(mul(A,d),add(mul(B1,d),r),mul(B2,d),'hyp',weaken(add(mul(B1,d),r),mul(B2,d),cap)))));
lemma('scope_approx_abs_zero',[g,d],[lt(0,d),le(add(mul(g,d),mul(g,d)),0)],eq(g,0),
 eqLE(g,0,trans(g,mul(g,d),0,leMul(g,d),trans(mul(g,d),add(mul(g,d),mul(g,d)),0,convert(mul(g,d),add(mul(g,d),mul(g,d)),add(mul(g,d),0),add(mul(g,d),mul(g,d)),plus(mul(g,d),mul(g,d),0,mul(g,d),refl(mul(g,d)),zero(mul(g,d)))),'hyp')),zero(g)));
lemma('scope_approx_scale',[r,d,k],[lt(r,d),lt(0,k)],lt(mul(r,k),mul(d,k)),timesLt(r,d,k,k,'hyp','hyp',refl(k)));
const trA=mul(mul(r,e),e),trL=mul(mul(g,e),t),trR=mul(d,t);
lemma('scope_approx_cross_transport',[r,e,d,g,t],[lt(0,d),lt(trA,t),eq(mul(mul(r,d),e),mul(g,t))],lt(mul(g,e),d),cancelMulLt(mul(g,e),d,t,convert(s(trL),trR,s(mul(trA,d)),mul(t,d),timesLt(trA,t,d,d,'hyp','hyp',refl(d)),congr(k,s(k),trL,mul(trA,d),via(mul(mul(g,t),e),'ring',mul(mul(mul(r,d),e),e),congr(k,mul(k,e),mul(g,t),mul(mul(r,d),e),sym()),'ring')),'ring')));
const X=[g,e,d,L,R],Y=[bp,bn,fp,fn,d,r],Z=[g,d],W=[r,d,k],T=[r,e,d,g,t];const forms=[every(X,impl(...distHs,conj(le(e,d),lt(L,add(R,d)),lt(R,add(L,d))))),every(Y,impl(...roundHs,le(A,B1))),every(Z,impl(lt(0,d),le(add(mul(g,d),mul(g,d)),0),eq(g,0))),every(W,impl(lt(r,d),lt(0,k),lt(mul(r,k),mul(d,k)))),every(T,impl(lt(0,d),lt(trA,t),eq(mul(mul(r,d),e),mul(g,t)),lt(mul(g,e),d)))];
lemma('scope_rat_approx',[],[],conj(...forms),pack(gens(X,intros(distHs.length,apply('scope_approx_distance',X))),gens(Y,intros(roundHs.length,apply('scope_approx_round',Y))),gens(Z,intros(2,apply('scope_approx_abs_zero',Z))),gens(W,intros(2,apply('scope_approx_scale',W))),gens(T,intros(3,apply('scope_approx_cross_transport',T)))));
const id='scope_rat_approx',proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);const worker=prover([]);try{
 if(process.env.TRIAL){const q=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(q.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,5)}))))}
 else if(process.env.VERIFY){let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<7500000)await new Promise(r=>setTimeout(r,15000))}while(avail<7500000);const result=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!result.ok){console.log(result.trial?.issues?.slice(0,5));process.exitCode=1}else{const out='.work/rat-recovery/scope_rat_approx_full';saveResult(result,out);console.log('retained',installReplayArtifacts(result,out));console.log('stock',result.evidence.sha256.task)}}
 else throw Error('explicit mode')
}finally{await worker.close()}
