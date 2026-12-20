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

// In the ratio (a+b)! / a!, every one of the b factors lies in
// [a+1, a+b]. Work with products throughout, including b = 0.
const [a,b,m,k,x,y,z,p,q,u,w,t]=vars(
  'a b base exponent start result previous power previousPower u w temporary')
const sum=add(a,b),next=add(a,s(b)),xy=mul(x,p),tz=mul(s(sum),z)
const leftSide=mul(mul(x,q),m),twice=mul(2,a)
const baseEq=via(mul(x,1),congr(t,mul(x,t),p,1,zeroPower(m,p)),
  x,'ring',sameFact(a,x,y,'hyp',setFact(add(a,0),a,y,'ring')))
const readLast=body=>peelPower(m,b,p,q,peelFact(sum,y,z,body,
  setFact(next,s(sum),y,'ring')))
const shifted=via(mul(x,mul(q,m)),congr(t,mul(x,t),p,mul(q,m)),'ring')
for(const [name,lower] of [['lower',true],['upper',false]]){
  const bound=b=>lower?le(m,s(a)):le(add(a,b),m)
  const value=(p,y)=>lower?le(mul(x,p),y):le(y,mul(x,p))
  const lift=d=>gens([p,y],intros(3,d))
  const target=every([b,p,y],impl(P(m,b,p),F(sum,y),bound(b),value(p,y)))
  const top=convert(s(sum),m,next,m,'hyp')
  const ih=invoke([u,w],[P(m,b,u),F(sum,w),bound(b)],value(u,w),[q,z],
    ['hyp','hyp',lower?'hyp':weaken(sum,m,top)])
  const pref=trans(m,s(a),s(sum),'hyp',succLe(a,sum,witness(b)))
  const tStep=lower?times(mul(x,q),z,m,s(sum),ih,pref):times(z,mul(x,q),s(sum),m,ih,top)
  const last=via(tz,'hyp','ring')
  const tr=lower?convert(xy,y,leftSide,mul(z,s(sum)),tStep,shifted,sym(last)):
    convert(y,xy,mul(z,s(sum)),leftSide,tStep,last,sym(shifted))
  lemma('factorial_power_'+name,[a,m,x],[F(a,x)],target,induct(b,
    lift(lower?fromEq(xy,y,baseEq):fromEq(y,xy,sym(baseEq))),lift(readLast(tr))))
}
const bound=(lower,a,b,m,x,p,y,h,e,d,f)=>{
  const [i,j,k]=vars('index power result')
  const hyp=lower?le(m,s(a)):le(add(a,i),m)
  const conclusion=lower?le(mul(x,j),k):le(k,mul(x,j))
  return invoke([i,j,k],[P(m,i,j),F(add(a,i),k),hyp],conclusion,[b,p,y],[d,f,h],
    apply('factorial_power_'+(lower?'lower':'upper'),[a,m,x],[e]))
}
lemma('nat_factorial_mul_pow_le_factorial',[a,b,x,p,y],[F(a,x),P(add(a,1),b,p),F(sum,y)],le(xy,y),
  bound(true,a,b,add(a,1),x,p,y,fromEq(add(a,1),s(a))))
lemma('nat_factorial_mul_pow_sub_le_factorial',[a,b],[le(a,b)],
  every([x,k,p,y],impl(F(a,x),sub(b,a,k),P(a,k,p),F(b,y),le(xy,y))),
  gens([x,k,p,y],intros(4,bound(true,a,k,a,x,p,y,use('le_succ',a),'hyp','hyp',
    setFact(b,add(a,k),y,sym(subEq(b,a,k)))))))
lemma('nat_factorial_le_pow',[a,y,p],[F(a,y),P(a,a,p)],le(y,p),
  convert(y,p,y,mul(1,p),bound(false,0,a,a,1,p,y,fromEq(add(0,a),a),use('factorial_start'),
    'hyp',setFact(a,add(0,a),y,'ring'))))
const back=setFact(twice,add(a,a),y,'ring')
lemma('nat_factorial_two_mul_le',[a,y,p,x],[F(twice,y),P(twice,a,p),F(a,x)],le(y,mul(p,x)),
  convert(y,mul(p,x),y,xy,bound(false,a,a,twice,x,p,y,fromEq(add(a,a),twice),'hyp','hyp',back)))
const atZero=via(mul(1,x),congr(t,mul(t,x),p,1,zeroPower(2,p,setPower(2,a,0,p,'hyp'))),
  x,'ring',sameFact(a,x,y,'hyp',setFact(twice,a,y,rw(a,0,'hyp'))))
lemma('nat_two_pow_mul_factorial_le_factorial_two_mul',[a,p,x,y],[P(2,a,p),F(a,x),F(twice,y)],
  le(mul(p,x),y),cases(le(mul(p,x),y),eq(a,0),fromEq(mul(p,x),y,atZero),
    convert(mul(p,x),y,xy,y,bound(true,a,a,2,x,p,y,succLe(1,a,pos(a)),'hyp','hyp',back))))
