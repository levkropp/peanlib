import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,every,ex,gens,intro,intros,pack,lemma,apply,use,cases,mp,via,sym,congr,witness,request} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,strict,notLe,notLt,plus,plusLt,times,timesLt,convert,eqLE,unsucc,cancel,cancelLt,cancelMulLt} from '../../tools/order.mjs';
import {pos,dvdLE} from '../../tools/divisibility.mjs';
import {leMul} from '../../tools/adjust.mjs';
import {coprime as C} from '../../tools/graphs.mjs';
import {divides as dvd} from '../../tools/sequence.mjs';
import {cancelCoprime} from '../../tools/scaling.mjs';
import {flipC} from '../../tools/coprime.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [a,d,b,e,g,B,k]=vars('a d b e g bound temporary');
const X=mul(a,e),Y=mul(b,d);
const dvdD=cancelCoprime(d,e,a,witness(b,via(mul(b,d),'ring',Y,'ring',X,sym(),'ring')),flipC(a,d));
const dvdE=cancelCoprime(e,d,b,witness(a,via(mul(a,e),'ring',X,'ring',Y,'hyp','ring')),flipC(b,e));
lemma('scope_finite_reduced_den',[a,d,b,e],[lt(0,d),lt(0,e),C(a,d),C(b,e),eq(X,Y)],eq(e,d),
 eqLE(e,d,dvdLE(e,d,dvdE,intro(mp(eq(0,d),ne(0,d),sym()))),dvdLE(d,e,dvdD,intro(mp(eq(0,e),ne(0,e),sym())))));
const zsum=eq(add(X,Y),0);
const x0=eqLE(X,0,convert(X,0,add(X,0),add(X,Y),plus(X,X,0,Y,refl(X),zero(Y)),'ring','hyp'),zero(X));
const y0=eqLE(Y,0,convert(Y,0,add(0,Y),add(X,Y),plus(0,X,Y,Y,zero(X),refl(Y)),'ring','hyp'),zero(Y));
lemma('scope_finite_sum_zero',[a,d,b,e],[zsum],eq(X,Y),via(0,x0,sym(y0)));
const eqs=[eq(add(X,g),Y),eq(add(Y,g),X),eq(g,add(X,Y))];
const goal=le(add(b,e),add(a,d));
const hs=[lt(0,d),lt(0,e),C(a,d),C(b,e),lt(mul(g,e),d)];
const gp=leLt(g,mul(g,e),d,leMul(g,e),'hyp');
const zeroX=[via(add(X,0),'ring',add(X,g),congr(k,add(X,k),0,g,sym()),'hyp'),
 via(add(Y,g),sym(),add(Y,0),congr(k,add(Y,k),g,0),'ring'),
 apply('scope_finite_sum_zero',[a,d,b,e],[via(g,sym(),'hyp')])];
for(let i=0;i<3;i++){
 const denBound=cases(le(e,d),eq(g,0),fromEq(e,d,apply('scope_finite_reduced_den',[a,d,b,e],['hyp','hyp','hyp','hyp',zeroX[i]])),weaken(e,d,leLt(e,mul(g,e),d,convert(e,mul(g,e),e,mul(e,g),leMul(e,g,pos(g))),'hyp')));
 const upperY=[fromEq(Y,add(X,g),sym()),
  trans(Y,X,add(X,g),convert(Y,X,add(Y,0),add(Y,g),plus(Y,Y,0,g,refl(Y),zero(g)),'ring','hyp'),convert(X,add(X,g),add(X,0),add(X,g),plus(X,X,0,g,refl(X),zero(g)))),
  convert(Y,add(X,g),add(0,Y),add(X,add(X,Y)),plus(0,X,Y,add(X,Y),zero(X),convert(Y,add(X,Y),add(0,Y),add(X,Y),plus(0,X,Y,Y,zero(X),refl(Y)))),'ring',congr(k,add(X,k),add(X,Y),g,sym()))];
 const cap=convert(s(add(X,g)),mul(s(a),d),s(add(g,X)),add(d,mul(a,d)),plusLt(g,d,X,mul(a,d),gp,times(a,a,e,d,refl(a),denBound)));
 const bn=unsucc(b,a,cancelMulLt(b,s(a),d,leLt(Y,add(X,g),mul(s(a),d),upperY[i],cap)));
 lemma('scope_finite_approx_case_'+i,[a,d,b,e,g],[...hs,eqs[i]],goal,plus(b,a,e,d,bn,denBound));
}
const target=every([a,d],impl(lt(0,d),C(a,d),ex(B,every([b,e,g],impl(lt(0,e),C(b,e),lt(mul(g,e),d),conj(...eqs.map(q=>imp(q,le(add(b,e),B)))))))));
lemma('scope_rat_approx_finite',[],[],target,gens([a,d],intros(2,witness(add(a,d),gens([b,e,g],intros(3,pack(...eqs.map((_,i)=>intro(apply('scope_finite_approx_case_'+i,[a,d,b,e,g]))))))))));
const id='scope_rat_approx_finite',proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);const worker=prover([]);try{
 if(process.env.TRIAL){const q=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(q.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,5)}))))}
 else if(process.env.VERIFY){let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<7500000)await new Promise(r=>setTimeout(r,15000))}while(avail<7500000);const result=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!result.ok){console.log(result.trial?.issues?.slice(0,5));process.exitCode=1}else{const out='.work/rat-recovery/'+id;saveResult(result,out);console.log('retained',installReplayArtifacts(result,out));console.log('stock',result.evidence.sha256.task)}}
 else throw Error('explicit mode')
}finally{await worker.close()}
