import '../../tools/proofs.mjs'
import './bertrand-discrete-exponent-binary.mjs'
import './bertrand-dyadic-block.mjs'
import {vars,s,add,mul,eq,le,lt,imp,neg,all,every,impl,gen,gens,congr,intro,intros,invoke,use,apply,lemma,request,witness,via,sym} from '../../tools/calculus.mjs'
import {power as P,quotient as Q,sqrt as S} from '../../tools/graphs.mjs'
import {refl,trans,times,convert,change,ltLe,leLt,weaken} from '../../tools/order.mjs'
import {readPower} from '../../tools/recursion.mjs'
import {sumPower,stepPower,setPower,powerValue} from '../../tools/power.mjs'
import {lowerQ} from '../../tools/division.mjs'
import {bin,closedEq} from './bertrand-binary-arith.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [n,r,q,t,u,x,y,z,v,k,i,a,b,c]=vars('input squareRoot third dyadic twoPow smallPower primePower mainPower raised index exp term extra last')
const A=mul(128,64),C=mul(16,16),U=mul(u,u),D=mul(4,A)
const B=mul(mul(C,C),U),L=add(16,mul(2,t)),E=mul(L,s(r))
const twon=mul(2,n),F=add(twon,1)
const p16=(k)=>{
 if(!k)return use('power_start',2)
 const prev=bin(2**(k-1)), val=bin(2**k)
 return powerValue(2,s(k-1),mul(prev,2),val,closedEq(mul(prev,2),val),stepPower(2,k-1,prev,p16(k-1)))
}
const p16CF=powerValue(2,16,bin(65536),mul(C,C),closedEq(bin(65536),mul(C,C)),p16(16))
const uSquare=setPower(2,add(t,t),mul(2,t),U,'ring',sumPower(2,t,t,u,u,'hyp','hyp'))
const pB=sumPower(2,16,mul(2,t),mul(C,C),U,p16CF,uSquare)
const upA=times(2,2,s(n),mul(D,U),refl(2),'hyp')
lemma('bertrand_exp_big_base',[n],[],le(add(mul(2,n),1),mul(2,s(n))),witness(1,'ring'))
const baseBound=trans(F,mul(2,s(n)),B,use('bertrand_exp_big_base',n),
 convert(mul(2,s(n)),B,mul(2,s(n)),mul(2,mul(D,U)),upA,'rfl',
 via(mul(mul(2,D),U),sym(use('mul_assoc',2,D,U)),congr(k,mul(k,U),mul(2,D),mul(C,C),closedEq(mul(2,D),mul(C,C))))))
const origBound=trans(twon,F,B,witness(1,'ring'),baseBound)
const Vbound=invoke([i,a,b],[P(twon,i,a),P(B,i,b)],le(a,b),[r,x,v],['hyp','hyp'],apply('power_mono_base',[twon,B],[origBound]))
const W=mul(v,B)
const pW=stepPower(B,r,v,'hyp')
const pE=invoke([i,a],[P(B,i,a)],P(2,mul(L,i),a),[s(r),W],[pW],apply('power_mul_exponents',[2,L,B],[pB]))
const p4=(a,b)=>invoke([i,k],[P(4,i,k)],P(2,mul(2,i),k),[a,b],['hyp'],
 apply('power_mul_exponents',[2,2,4],[powerValue(2,2,mul(2,2),4,'ring',use('power_at_two',2))]))
const yW=mul(y,W)
const pCombined=sumPower(2,mul(2,q),E,y,W,p4(q,y),pE)
const rootBound=apply('scope_bertrand_dyadic_root_bound',[n,u,r])
const qBound=lowerQ(twon,3,q)
const expLt=apply('scope_bertrand_discrete_exponent',[t,u,n,r,q],['hyp','hyp','hyp',rootBound,qBound])
const strict=apply('power_strict_exponent',[2,add(mul(2,q),E),mul(2,n),yW,z],[witness(0),expLt,pCombined,p4(n,z)])
const smaller=times(F,B,x,v,baseBound,Vbound)
const lower=times(mul(F,x),mul(B,v),y,y,smaller,refl(y))
const reorder=lemma('bertrand_power_reorder',[a,b,c],[],eq(mul(mul(a,b),c),mul(c,mul(b,a))),'ring')
const allLower=convert(mul(mul(F,x),y),yW,mul(mul(F,x),y),mul(mul(B,v),y),lower,'rfl',use('bertrand_power_reorder',B,v,y))
lemma('scope_bertrand_dyadic_power_inequality',[n,r,q,t,u,x,y,z],[P(2,t,u),lt(0,u),le(mul(A,U),n),lt(n,mul(D,U)),S(twon,r),Q(twon,3,q),P(twon,r,x),P(4,q,y),P(4,n,z)],lt(mul(mul(F,x),y),z),
 readPower(B,r,v,leLt(mul(mul(F,x),y),yW,z,allLower,strict)))
const worker=prover([])
try{const req=request('scope_bertrand_dyadic_power_inequality'),task=[req[0],req[1],'?'];const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,1).map(e=>({path:e.path,reason:e.reason}))));if(r.ok&&r.kernel)saveResult(r,here('.work/int-prime-reuse/bertrand-dyadic-power-inequality-proof'))}finally{await worker.close()}
