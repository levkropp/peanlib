import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../tools/order.mjs';
import {power as P,modEq as M,coprime as C,odd as O,even as E} from '../../tools/graphs.mjs';
import {divides as D,either} from '../../tools/sequence.mjs';
import {pos,iff,forward,reverse,factor,dvdLE} from '../../tools/divisibility.mjs';
import {readPower,samePower} from '../../tools/recursion.mjs';
import {sumPower,zeroPower,onePower,stepPower,peelPower,setPower} from '../../tools/power.mjs';
import {powPos} from '../../tools/fact.mjs';
import {odd} from '../../tools/odd.mjs';
import {nonzero} from '../../tools/prime.mjs';
import {cancelCoprime,unscaleDvd,scaleDvd} from '../../tools/scaling.mjs';
import {flipC} from '../../tools/coprime.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [k,e,a,x,u,y,q,r,j,d,w,t,N,X,Y,A]=vars('exp power base result prev powerprev half quarter index divisor quotient oddcoeff bound value1 value2 base2');
const bound=(e,x)=>{let q=v('quotient');return ex(q,eq(x,add(1,mul(mul(4,e),q))))};
const exact5=(e,x)=>{let q=v('oddquotient');return ex(q,eq(x,add(1,mul(mul(4,e),add(mul(2,q),1)))))};
const upperGoal=k=>every([e,a,x],impl(P(2,s(k),e),O(a),P(a,e,x),bound(e,x)));
const baseOddFixed=gens([e,a,x],intros(3,have(eq(e,2),samePower(2,1,e,2,'hyp',onePower(2)),
 have(eq(x,mul(a,a)),samePower(a,e,x,mul(a,a),'hyp',setPower(a,2,e,mul(a,a),sym(),apply('power_at_two',[a]))),
  obtain(q,eq(a,add(mul(2,q),1)),'hyp',cases(bound(e,x),E(q),obtain(r,eq(q,add(r,r)),'hyp',witness(mul(r,add(mul(2,r),1)),rw(x,mul(a,a),'hyp',rw(a,add(mul(2,q),1),'hyp',rw(q,add(r,r),'hyp',rw(e,2,'hyp')))))) ,
  obtain(r,eq(q,add(mul(2,r),1)),odd(q,'hyp'),witness(mul(add(mul(2,r),1),add(r,1)),rw(x,mul(a,a),'hyp',rw(a,add(mul(2,q),1),'hyp',rw(q,add(mul(2,r),1),'hyp',rw(e,2,'hyp'))))))))))));
const xSquared=(a,e,u,x,y)=>samePower(a,e,x,mul(y,y),'hyp',setPower(a,add(u,u),e,mul(y,y),via(mul(u,2),'ring',sym()),sumPower(a,u,u,y,y,'hyp','hyp')));
const upperStep=gens([e,a,x],intros(3,peelPower(2,s(k),e,u,readPower(a,u,y,
 have(eq(x,mul(y,y)),xSquared(a,e,u,x,y),
 obtain(q,eq(y,add(1,mul(mul(4,u),q))),invoke([X,A,Y],[P(2,s(k),X),O(A),P(A,X,Y)],bound(X,Y),[u,a,y]),
  witness(add(q,mul(mul(2,u),mul(q,q))),rw(x,mul(y,y),'hyp',rw(y,add(1,mul(mul(4,u),q)),'hyp',rw(e,mul(u,2),'hyp'))))))))));
lemma('carm_two_power_odd_period',[],[],all(k,upperGoal(k)),induct(k,baseOddFixed,upperStep));
const order5Goal=k=>every([e,x],impl(P(2,k,e),P(5,e,x),exact5(e,x)));
const base5=gens([e,x],intros(2,have(eq(e,1),zeroPower(2,e),have(eq(x,5),samePower(5,e,x,5,'hyp',setPower(5,1,e,5,sym(),onePower(5))),witness(0,rw(x,5,'hyp',rw(e,1,'hyp')))))));
const vOdd=add(mul(2,q),1);
const b0=v('odd multiplier'),term=v('ring argument');
const sqL=(u,b)=>add(1,mul(mul(4,u),b));
const sqInner=(u,b)=>add(b,mul(mul(2,u),mul(b,b)));
lemma('carm_affine_square_algebra',[u,b0],[],eq(mul(sqL(u,b0),sqL(u,b0)),add(1,mul(mul(8,u),sqInner(u,b0)))),'ring');
const oddNext=(u,q,b)=>add(mul(2,add(q,mul(u,mul(b,b)))),1);
lemma('carm_affine_odd_algebra',[u,q,b0],[eq(b0,add(mul(2,q),1))],eq(sqInner(u,b0),oddNext(u,q,b0)),
  via(add(add(mul(2,q),1),mul(mul(2,u),mul(b0,b0))),congr(term,add(term,mul(mul(2,u),mul(b0,b0))),b0,add(mul(2,q),1)),'ring'));
const ring5=via(add(1,mul(mul(8,u),sqInner(u,vOdd))),use('carm_affine_square_algebra',u,vOdd),
 add(1,mul(mul(8,u),oddNext(u,q,vOdd))),congr(term,add(1,mul(mul(8,u),term)),sqInner(u,vOdd),oddNext(u,q,vOdd),apply('carm_affine_odd_algebra',[u,q,vOdd],['rfl'])),
 add(1,mul(mul(4,mul(u,2)),oddNext(u,q,vOdd))),congr(term,add(1,mul(term,oddNext(u,q,vOdd))),mul(8,u),mul(4,mul(u,2)),'ring'),'rfl');
const step5=gens([e,x],intros(2,peelPower(2,k,e,u,readPower(5,u,y,have(eq(x,mul(y,y)),xSquared(5,e,u,x,y),
 obtain(q,eq(y,add(1,mul(mul(4,u),vOdd))),invoke([X,Y],[P(2,k,X),P(5,X,Y)],exact5(X,Y),[u,y]),
 witness(add(q,mul(u,mul(vOdd,vOdd))),rw(x,mul(y,y),'hyp',rw(y,add(1,mul(mul(4,u),vOdd)),'hyp',rw(e,mul(u,2),'hyp',ring5))))))))));
lemma('carm_two_power_five_exact_lte',[],[],all(k,order5Goal(k)),induct(k,base5,step5));
const names=['carm_two_power_odd_period','carm_two_power_five_exact_lte'];
lemma('scope_two_power_lte_core',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))));
const proof=request('scope_two_power_lte_core'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);
const worker=prover([]);try{if(process.env.TRIAL){const t=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(t.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,10).map(({reason,path,goal})=>({reason,path,goal}))}))));process.exitCode=t.results.every(r=>r.ok)?0:1;}else{const t=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!t.ok){console.log(JSON.stringify(t.trial?.issues?.slice(0,10).map(({reason,path,goal})=>({reason,path,goal}))??t.trial));process.exitCode=1}else{saveResult(t,'.work/nat-carmichael-two143/core');console.log('checked',t.evidence.sha256.task)}}}finally{await worker.close()}




