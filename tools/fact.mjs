import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {power as P,factorial as F,modEq as M,sub,quotient as Q,remainder as R,even} from './graphs.mjs'
import {entry,divides as dvd,either} from './sequence.mjs'
import {readPower,readFact,samePower,sameFact} from './recursion.mjs'
import {pos,iff,factor,forward,reverse,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {mulCancel} from './mod-cancel.mjs'
import {dividesThrough,selfDvd} from './euclid.mjs'
import {mulDivides,dividesMul,factorLeft,factorRight} from './scaling.mjs'

const [a,b,c,n,m,k,x,y,z,u,w,t,p,q,r,j]=vars(
  'a b c n m k value other result first second temporary p q r j')
const inc=n=>add(n,1)
export const zeroFact=(x,p)=>apply('factorial_at_zero',[x],[p])
export const nextFact=(n,x,y,p,q)=>apply('factorial_at_succ',[n,x,y],[p,q])
export const stepFact=(n,x,p)=>apply('factorial_step',[n,x],[p])
export const peelFact=(n,z,x,body,d)=>obtain(x,and(F(n,x),eq(z,mul(s(n),x))),
  apply('factorial_peel',[n,z],[d]),unpack([F(n,x),eq(z,mul(s(n),x))],'hyp',body))
export const setFact=(n,m,x,e,p='hyp')=>change(t=>F(t,x),n,m,e,p)
export const factValue=(n,x,y,e,p='hyp')=>change(t=>F(n,t),x,y,e,p)
lemma('nat_factorial_zero',[x],[F(0,x)],eq(x,1),zeroFact(x))
lemma('nat_factorial_succ',[a,x,y],[F(inc(a),x),F(a,y)],eq(x,mul(inc(a),y)),
  via(mul(s(a),y),nextFact(a,y,x,'hyp',setFact(inc(a),s(a),x,'ring')),'ring'))
lemma('factorial_at_one',[],[],F(1,1),
  factValue(1,mul(1,1),1,'ring',stepFact(0,1,use('factorial_start'))))
lemma('factorial_at_two',[],[],F(2,2),
  factValue(2,mul(2,1),2,'ring',stepFact(1,1,use('factorial_at_one'))))
lemma('nat_factorial_one',[x],[F(1,x)],eq(x,1),sameFact(1,x,1,'hyp',use('factorial_at_one')))
lemma('nat_factorial_two',[x],[F(2,x)],eq(x,2),sameFact(2,x,2,'hyp',use('factorial_at_two')))
const predEq=via(add(1,x),'ring',subEq(a,1,x,pos(a)))
const recompute=nextFact(x,y,z,'hyp',setFact(a,s(x),z,sym(predEq)))
lemma('nat_mul_factorial_pred',[a],[neg(eq(a,0))],
  every([x,y,z],impl(sub(a,1,x),F(x,y),F(a,z),eq(mul(a,y),z))),
  gens([x,y,z],intros(3,via(mul(s(x),y),congr(t,mul(t,y),a,s(x),sym(predEq)),sym(recompute)))))
const ihPos=invoke([u],[F(n,u)],lt(0,u),[y])
const stepPos=peelFact(n,x,y,change(t=>lt(0,t),mul(s(n),y),x,sym(),
  posMul(s(n),y,posSucc(n),ihPos)))
lemma('nat_factorial_pos',[],[],every([n,x],imp(F(n,x),lt(0,x))),
  induct(n,gen(x,intro(change(t=>lt(0,t),1,x,sym(zeroFact(x)),posSucc(0)))),gen(x,intro(stepPos))))
export const factPos=(n,x,d)=>mp(F(n,x),use('nat_factorial_pos',n,x),d)
export const factNz=(n,x,d)=>intro(mp(eq(0,x),ne(0,x,factPos(n,x,d)),sym()))
lemma('nat_factorial_ne_zero',[n],[],neg(all(x,imp(F(n,x),eq(x,0)))),
  intro(readFact(n,x,mp(eq(x,0),factNz(n,x),invoke([u],[F(n,u)],eq(u,0),[x])))))
const onePower=gen(x,intro(change(t=>le(1,t),1,x,sym(apply('power_at_zero',[a,x])),refl(1))))
const powEnd=mul(y,a)
const ihPow=invoke([u],[P(a,n,u)],lt(0,u),[y],[left(eq(x,powEnd))])
const advPow=obtain(y,and(P(a,n,y),eq(x,powEnd)),apply('power_peel',[a,n,x]),
  change(t=>lt(0,t),powEnd,x,sym(right(P(a,n,y))),posMul(y,a,ihPow)))
lemma('power_pos',[a],[lt(0,a)],every([n,x],imp(P(a,n,x),lt(0,x))),
  induct(n,onePower,gen(x,intro(advPow))))
export const powPos=(a,n,x,h,d)=>invoke([u,w],[P(a,u,w)],lt(0,w),[n,x],[d],apply('power_pos',[a],[h]))
lemma('nat_one_le_pow_prime',[a,b,x],[P(inc(b),a,x)],le(1,x),
  powPos(inc(b),a,x,change(t=>lt(0,t),s(b),inc(b),'ring',posSucc(b))))
