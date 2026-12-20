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
import {zeroFact,nextFact,stepFact,peelFact,setFact,factValue,factPos,factNz,powPos} from './fact.mjs'
import {factDvd,monoFact,strictFact} from './fact-order.mjs'
import {onePower,zeroPower,stepPower,nextPower,setPower,powerValue,peelPower,sumPower,monoPow} from './power.mjs'

// A small example where a geometric sequence dominates a polynomial.
// The recurrence is checked for every index, including zero.
const [n,x,y,z,k,p,q,t]=vars('index square power previous k p q temporary')
const sq=n=>mul(n,n),twice=n=>mul(2,n),poly=n=>add(twice(sq(n)),1)
const leSquare=cases(le(n,sq(n)),eq(n,0),fromEq(n,sq(n),rw(n,0,'hyp')),
  convert(n,sq(n),mul(n,1),sq(n),times(n,n,1,n,refl(n),pos(n))))
lemma('self_le_square',[n],[],le(n,sq(n)),leSquare)
const row=(a,b)=>add(add(twice(sq(n)),a),b)
const establish=convert(poly(s(n)),mul(poly(n),4),row(3,mul(4,n)),row(4,mul(6,sq(n))),
  plus(add(twice(sq(n)),3),add(twice(sq(n)),4),mul(4,n),mul(6,sq(n)),
    witness(1),times(4,6,n,sq(n),witness(2),use('self_le_square',n))))
lemma('quadratic_succ_bound',[n],[],le(poly(s(n)),mul(poly(n),4)),establish)
const start=gen(y,intro(fromEq(poly(0),y,
  via(1,'ring',sym(zeroPower(2,y,setPower(2,twice(0),0,y,'ring')))))))
const four=powerValue(2,2,sq(2),4,'ring',use('power_at_two',2))
const group=setPower(2,add(twice(n),2),twice(s(n)),mul(z,4),'ring',
  sumPower(2,twice(n),2,z,4,'hyp',four))
const ih=invoke([p],[P(2,twice(n),p)],le(poly(n),p),[z])
const step=readPower(2,twice(n),z,trans(poly(s(n)),mul(poly(n),4),y,
  use('quadratic_succ_bound',n),change(t=>le(mul(poly(n),4),t),mul(z,4),y,
    samePower(2,twice(s(n)),mul(z,4),y,group),times(poly(n),z,4,4,ih,refl(4)))))
lemma('quadratic_power_bound',[],[],every([n,y],imp(P(2,twice(n),y),le(poly(n),y))),
  induct(n,start,gen(y,intro(step))))
lemma('nat_two_mul_sq_add_one_le_two_pow_two_mul',[n,x,y],[P(n,2,x),P(2,twice(n),y)],
  le(add(twice(x),1),y),change(t=>le(add(twice(t),1),y),sq(n),x,
    samePower(n,2,sq(n),x,use('power_at_two',n)),
    mp(P(2,twice(n),y),use('quadratic_power_bound',n,y))))
