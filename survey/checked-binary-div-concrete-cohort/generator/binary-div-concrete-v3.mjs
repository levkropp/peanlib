import '../tools/proofs.mjs'
import {entries,request,vars,s,add,mul,eq,lt,le,imp,and,conj,every,intro,pack,both,left,right,absurd,via,sym,rw,lemma,apply,use,witness} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,ltLe,leLt,eqLE,convert,change,cancelLt,succLe} from '../tools/order.mjs'
import {sub as Sub,division as Div, quotient as Q, remainder as R} from '../tools/graphs.mjs'
import {subEq} from '../tools/truncated.mjs'
import {addRightCan} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,b,p,n,e,f,P,N,d,q,r,t]=vars('a b pos neg aBit bBit outPos outNeg divisor quotient remainder rest')
const two=x=>add(x,x),lhs=add(add(two(a),e),N),rhs=add(add(two(b),f),P),mid=two(n),balance=eq(add(a,n),add(b,p)),step=eq(add(add(two(p),e),N),add(add(two(n),f),P));
const lifted=addRightCan(lhs,rhs,mid,via(add(add(two(add(a,n)),e),N),'ring',add(add(two(add(b,p)),e),N),rw(add(a,n),add(b,p),'hyp'),add(two(b),add(add(two(p),e),N)),'ring',add(two(b),add(add(two(n),f),P)),rw(add(add(two(p),e),N),add(add(two(n),f),P),'hyp'),'ring'));
lemma('binary_sub_shift_balance',[a,b,p,n,e,f,P,N],[balance,step],eq(lhs,rhs),lifted);
const posEq=eq(add(b,p),a),negEq=eq(add(a,n),b);
const posZero=apply('rp_zero_equal',[p],[cancel(p,0,b,convert(add(p,b),add(0,b),a,b,'hyp',via(add(b,p),'ring','hyp')))]);
lemma('binary_sub_positive',[a,b,p],[posEq],Sub(a,b,p),both(intro('hyp'),intro(posZero)));
const aLeB=witness(n,'hyp');
const negEqAB=eqLE(a,b,aLeB,'hyp');
lemma('binary_sub_negative',[a,b,n],[negEq],Sub(a,b,0),both(intro(via(b,'ring',sym(negEqAB))),intro('ring')));
const nv=add(r,mul(d,two(q))),inputEq=eq(nv,a);
lemma('binary_div_aux_small',[a,d,q,r],[inputEq,lt(r,d)],Div(a,d,two(q),r),both('hyp',via(nv,'ring','hyp')));
const rsplit=eq(add(d,t),r),rSmall=cancelLt(t,d,d,change(x=>lt(x,add(d,d)),r,add(t,d),via(add(d,t),sym(),'ring'),change(x=>lt(r,x),mul(2,d),add(d,d),'ring','hyp')));
const qinc=via(add(add(d,t),mul(d,two(q))),'ring',nv,rw(add(d,t),r,'hyp'),'hyp');
lemma('binary_div_aux_large',[a,d,q,r,t],[inputEq,lt(r,mul(2,d)),rsplit],Div(a,d,s(two(q)),t),both(rSmall,qinc));
const appVal=add(two(a),e),appR=add(two(r),e);
const appEquation=via(add(two(add(mul(d,q),r)),e),rw(a,add(mul(d,q),r),sym()),'ring');
const bound1=convert(s(appR),two(s(r)),add(two(r),s(e)),add(two(r),2),plus(two(r),two(r),s(e),2,refl(two(r)),succLe(e,1,'hyp')));
const bound2=convert(two(s(r)),mul(2,d),add(s(r),s(r)),add(d,d),plus(s(r),d,s(r),d,'hyp','hyp'));
const appBound=trans(s(appR),two(s(r)),mul(2,d),bound1,bound2);
lemma('binary_div_append',[a,d,q,r,e],[lt(r,d),eq(add(mul(d,q),r),a),le(e,1)],and(eq(appVal,add(appR,mul(d,two(q)))),lt(appR,mul(2,d))),both(
 appEquation,appBound)); // Div hypotheses must expose both facts (adjusted below)
const predEq=eq(add(a,1),add(b,1));
lemma('binary_pred_cancel',[a,b],[predEq],eq(a,b),addRightCan(a,b,1));
lemma('binary_quot_zero',[a],[],Q(a,0,0),both(intro('ring'),intro(absurd(conflict(0,0,'hyp',refl(0))))));
lemma('binary_rem_zero',[a],[],R(a,0,a),both(intro('ring'),intro(absurd(conflict(0,0,'hyp',refl(0))))));
lemma('binary_pred_inverse',[a,p],[Sub(a,1,p),le(1,a)],eq(add(p,1),a),via(add(1,p),'ring',subEq(a,1,p)));
const names=['binary_sub_shift_balance','binary_sub_positive','binary_sub_negative','binary_div_aux_small','binary_div_aux_large','binary_div_append','division_total','division_unique','binary_pred_cancel','nat_mod_eq_zero_iff_dvd','binary_quot_zero','binary_rem_zero','binary_pred_inverse'];
lemma('scope_binary_div_concrete_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_binary_div_concrete_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
