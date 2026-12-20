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

const [a,b,k,n,m,x,y,z,u,w,t,p,q,r,j]=vars(
  'base b exponent n m value second result partial other replacement p q r j')
export const zeroPower=(a,x,d)=>apply('power_at_zero',[a,x],[d])
export const onePower=a=>use('power_at_one',a)
export const stepPower=(a,n,x,d)=>apply('power_step',[a,n,x],[d])
export const nextPower=(a,n,x,y,p,q)=>apply('power_at_succ',[a,n,x,y],[p,q])
export const setPower=(a,n,m,x,e,p='hyp')=>change(t=>P(a,t,x),n,m,e,p)
export const powerValue=(a,n,x,y,e,p='hyp')=>change(t=>P(a,n,t),x,y,e,p)
export const peelPower=(a,n,z,x,body,d)=>{
  const parts=[P(a,n,x),eq(z,mul(x,a))]
  return obtain(x,and(...parts),apply('power_peel',[a,n,z],[d]),unpack(parts,'hyp',body))
}
lemma('power_at_one',[a],[],P(a,1,a),
  powerValue(a,1,mul(1,a),a,'ring',stepPower(a,0,1,use('power_start',a))))
lemma('power_at_two',[a],[],P(a,2,mul(a,a)),stepPower(a,1,a,onePower(a)))
lemma('power_one_base',[],[],all(n,P(1,n,1)),
  induct(n,use('power_start',1),powerValue(1,s(n),mul(1,1),1,'ring',stepPower(1,n,1))))
lemma('power_zero_base',[n,x],[P(0,s(n),x)],eq(x,0),
  peelPower(0,n,x,y,via(mul(y,0),'hyp','ring')))

const xy=mul(x,y),nm=add(n,m)
const sumIH=invoke([p],[P(a,m,p)],P(a,nm,mul(x,p)),[u])
const sum0=powerValue(a,add(n,0),x,xy,sym(rw(y,1,zeroPower(a,y))),
  setPower(a,n,add(n,0),x,'ring'))
const sumStep=powerValue(a,add(n,s(m)),mul(mul(x,u),a),xy,
  via(mul(x,mul(u,a)),'ring',congr(t,mul(x,t),mul(u,a),y,sym())),
  setPower(a,s(nm),add(n,s(m)),mul(mul(x,u),a),'ring',stepPower(a,nm,mul(x,u),sumIH)))
lemma('power_add_exponents',[a,n,x],[P(a,n,x)],
  every([m,y],imp(P(a,m,y),P(a,nm,xy))),
  induct(m,gen(y,intro(sum0)),gen(y,intro(peelPower(a,m,y,u,sumStep)))))
export const sumPower=(a,n,m,x,y,d,e)=>{
  const [i,k]=vars('exponent value')
  return invoke([i,k],[P(a,i,k)],P(a,add(n,i),mul(x,k)),[m,y],[e],
    apply('power_add_exponents',[a,n,x],[d]))
}

const productIH=invoke([p],[P(x,m,p)],P(a,mul(n,m),p),[u])
const product0=powerValue(a,mul(n,0),1,y,sym(zeroPower(x,y)),
  setPower(a,0,mul(n,0),1,'ring',use('power_start',a)))
const productStep=powerValue(a,mul(n,s(m)),mul(u,x),y,sym(),
  setPower(a,add(mul(n,m),n),mul(n,s(m)),mul(u,x),'ring',
    sumPower(a,mul(n,m),n,u,x,productIH)))
lemma('power_mul_exponents',[a,n,x],[P(a,n,x)],
  every([m,y],imp(P(x,m,y),P(a,mul(n,m),y))),
  induct(m,gen(y,intro(product0)),gen(y,intro(peelPower(x,m,y,u,productStep)))))

const ab=mul(a,b)
const binary=(n,f)=>every([x,y],impl(P(a,n,x),P(b,n,y),f))
const startEq=rw(x,1,zeroPower(a,x),rw(y,1,zeroPower(b,y)))
const nextEq=rw(x,mul(u,a),'hyp',rw(y,mul(w,b),'hyp'))
const lift=d=>gens([x,y],intros(2,d))
const pairPeel=d=>lift(peelPower(a,n,x,u,peelPower(b,n,y,w,d)))
const bothIH=f=>invoke([p,q],[P(a,n,p),P(b,n,q)],f,[u,w])
const baseXY=powerValue(ab,0,1,xy,sym(startEq),use('power_start',ab))
const stepXY=powerValue(ab,s(n),mul(mul(u,w),ab),xy,sym(nextEq),
  stepPower(ab,n,mul(u,w),bothIH(P(ab,n,mul(p,q)))))
lemma('power_mul_bases',[a,b],[],all(n,binary(n,P(ab,n,xy))),
  induct(n,lift(baseXY),pairPeel(stepXY)))
const baseLe=fromEq(x,y,startEq)
const stepLe=convert(x,y,mul(u,a),mul(w,b),times(u,w,a,b,bothIH(le(p,q))),'hyp',sym())
lemma('power_mono_base',[a,b],[le(a,b)],all(n,binary(n,le(x,y))),
  induct(n,lift(baseLe),pairPeel(stepLe)))

const xDiv=change(t=>dvd(x,t),mul(x,z),y,
  samePower(a,m,mul(x,z),y,setPower(a,add(n,k),m,mul(x,z),'hyp',sumPower(a,n,k,x,z))),
  factorLeft(x,z))
lemma('power_dvd_of_le',[a,n,m,x,y],[le(n,m),P(a,n,x),P(a,m,y)],dvd(x,y),
  gap(k,n,m,readPower(a,k,z,xDiv)))
export const monoPow=(a,n,m,x,y,h,d,p,q)=>apply('power_mono_exponent',[a,n,m,x,y],[h,d,p,q])
const ynz=intro(mp(eq(0,y),ne(0,y,powPos(a,m,y)),sym()))
lemma('power_mono_exponent',[a,n,m,x,y],[lt(0,a),le(n,m),P(a,n,x),P(a,m,y)],le(x,y),
  dvdLE(x,y,apply('power_dvd_of_le',[a,n,m,x,y]),ynz))
const increase=convert(s(x),mul(x,a),s(mul(1,x)),mul(a,x),
  timesLt(1,a,x,x,'hyp',powPos(a,n,x,weaken(1,a)),refl(x)))
lemma('power_strict_exponent',[a,n,m,x,y],[lt(1,a),lt(n,m),P(a,n,x),P(a,m,y)],lt(x,y),
  ltLe(x,mul(x,a),y,increase,monoPow(a,s(n),m,mul(x,a),y,weaken(1,a),'hyp',stepPower(a,n,x))))

// Two common ways of comparing a power with its base.
const div=invoke([p],[P(a,b,p)],dvd(p,a),[x])
const grows=apply('power_strict_exponent',[a,1,b,a,x],['hyp','hyp',onePower(a)])
lemma('nat_not_pos_pow_dvd',[a,b],[lt(1,a),lt(1,b)],neg(all(x,imp(P(a,b,x),dvd(x,a)))),
  intro(readPower(a,b,x,conflict(a,x,grows,dvdLE(x,a,div,
    intro(mp(eq(0,a),ne(0,a,weaken(1,a)),sym())))))))
const predecessor=via(add(1,k),'ring',subEq(b,1,k,pos(b)))
const zEq=nextPower(a,k,x,y,'hyp',setPower(a,b,s(k),y,sym(predecessor)))
const exactDivision=apply('division_quotient',[y,a,x,0],[
  both(pos(a),via(mul(x,a),'ring',sym(zEq)))])
lemma('nat_pow_sub_one',[a,b],[neg(eq(a,0)),neg(eq(b,0))],
  every([k,x,y,z],impl(sub(b,1,k),P(a,k,x),P(a,b,y),Q(y,a,z),eq(x,z))),
  gens([k,x,y,z],intros(4,apply('quotient_unique',[y,a,x,z],[exactDivision]))))

const lin=(b,x)=>le(mul(a,b),x)
const old=invoke([p],[P(a,b,p)],lin(b,p),[y])
const aSmall=trans(a,mul(a,b),y,convert(a,mul(a,b),mul(a,1),mul(a,b),
  times(a,a,1,b,refl(a),pos(b))),old)
const twice=convert(mul(a,s(b)),x,add(mul(a,b),a),mul(y,a),
  trans(add(mul(a,b),a),add(y,y),mul(y,a),plus(mul(a,b),y,a,y,old,aSmall),
    convert(add(y,y),mul(y,a),mul(y,2),mul(y,a),times(y,y,2,a,refl(y),strict(1,a,pos(a),
      intro(mp(eq(a,1),'hyp',sym())))))),'ring',sym())
const first=change(t=>le(mul(a,s(t)),x),0,b,sym(),fromEq(mul(a,1),x,
  via(a,'ring',sym(samePower(a,1,x,a,setPower(a,s(b),1,x,rw(b,0,'hyp')),onePower(a))))))
const small=change(t=>le(mul(t,s(b)),x),0,a,sym(),convert(mul(0,s(b)),x,0,x,zero(x)))
const gain=cases(lin(s(b),x),eq(a,0),small,cases(lin(s(b),x),eq(b,0),first,
  peelPower(a,b,x,y,twice)))
lemma('nat_mul_le_pow',[a],[neg(eq(a,1))],every([b,x],imp(P(a,b,x),lin(b,x))),
  induct(b,gen(x,intro(convert(mul(a,0),x,0,x,zero(x)))),gen(x,intro(gain))))
