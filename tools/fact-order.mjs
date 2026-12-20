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

const [a,b,c,n,m,k,x,y,z,u,w,t,p,q,r,j]=vars(
  'a b c n m k value other result first second temporary p q r j')
const at=(a,b,x,y)=>[F(a,x),F(b,y)]
const pairs=(a,b,claim)=>every([x,y],impl(...at(a,b,x,y),claim))
const stepPair=d=>gens([x,y],intros(2,d))
const fromEqDvd=(x,y,d)=>apply('dvd_of_eq',[x,y],[d])
const base=gen(y,intro(fromEqDvd(x,y,sameFact(a,x,y,'hyp',setFact(add(a,0),a,y,'ring')))))
const prevDvd=invoke([u],[F(add(a,k),u)],dvd(x,u),[z])
const atNext=setFact(add(a,s(k)),s(add(a,k)),y,'ring')
const advance=peelFact(add(a,k),y,z,change(t=>dvd(x,t),mul(s(add(a,k)),z),y,sym(),
  dividesMul(x,s(add(a,k)),z,prevDvd)),atNext)
lemma('factorial_dvd_add',[a,x],[F(a,x)],every([k,y],imp(F(add(a,k),y),dvd(x,y))),
  induct(k,base,gen(y,intro(advance))))
const extend=invoke([u,w],[F(add(a,u),w)],dvd(x,w),[k,y],[setFact(b,add(a,k),y,sym())],
  apply('factorial_dvd_add',[a,x]))
lemma('nat_factorial_dvd_factorial',[a,b],[le(a,b)],pairs(a,b,dvd(x,y)),
  stepPair(gap(k,a,b,extend)))
export const factRel=(name,f,a,b,x,y,ps,d,e)=>{
  const [v1,v2]=vars('u w')
  return invoke([v1,v2],[F(a,v1),F(b,v2)],f(v1,v2),[x,y],[d,e],apply(name,[a,b],ps))
}
export const factDvd=(a,b,x,y,h,d,e)=>factRel('nat_factorial_dvd_factorial',dvd,a,b,x,y,[h],d,e)
const peelSelf=peelFact(k,x,y,witness(y,via(mul(s(k),y),congr(t,mul(t,y),a,s(k)),sym())),
  setFact(a,s(k),x,'hyp'))
lemma('self_dvd_factorial',[a,x],[lt(0,a),F(a,x)],dvd(a,x),
  obtain(k,eq(a,s(k)),posPred(a),peelSelf))
lemma('nat_dvd_factorial',[a,b],[lt(0,a),le(a,b)],all(y,imp(F(b,y),dvd(a,y))),
  gen(y,intro(readFact(a,x,dividesThrough(a,x,y,apply('self_dvd_factorial',[a,x]),factDvd(a,b,x,y))))))
lemma('nat_factorial_le',[a,b],[le(a,b)],pairs(a,b,le(x,y)),
  stepPair(dvdLE(x,y,factDvd(a,b,x,y),factNz(b,y))))
export const monoFact=(a,b,x,y,h,d,e)=>factRel('nat_factorial_le',le,a,b,x,y,[h],d,e)
lemma('nat_self_le_factorial',[a,x],[F(a,x)],le(a,x),
  cases(le(a,x),eq(a,0),change(t=>le(t,x),0,a,sym(),zero(x)),
    dvdLE(a,x,apply('self_dvd_factorial',[a,x],[pos(a)]),factNz(a,x))))

const inc=(a,x,h,p)=>change(t=>lt(t,mul(s(a),x)),mul(1,x),x,'ring',
  timesLt(1,s(a),x,x,succLe(1,a,h),factPos(a,x,p),refl(x)))
lemma('factorial_increase',[a,x],[lt(0,a),F(a,x)],lt(x,mul(s(a),x)),inc(a,x))
lemma('nat_factorial_lt_of_lt',[a,b],[lt(0,b),lt(b,a)],pairs(b,a,lt(x,y)),
  stepPair(ltLe(x,mul(s(b),x),y,inc(b,x),
    monoFact(s(b),a,mul(s(b),x),y,'hyp',stepFact(b,x)))))
export const strictFact=(a,b,x,y,h,k,d,e)=>{
  const [u,w]=vars('u w')
  return invoke([u,w],[F(a,u),F(b,w)],lt(u,w),[x,y],[d,e],
    apply('nat_factorial_lt_of_lt',[b,a],[h,k]))
}
const reverseLt=invoke([u,w],[F(b,u),F(a,w)],lt(u,w),[x,y])
lemma('nat_factorial_lt',[a,b],[lt(0,b)],iff(pairs(b,a,lt(x,y)),lt(b,a)),
  both(intro(['dne',intro(readFact(b,x,readFact(a,y,
    conflict(x,y,reverseLt,monoFact(a,b,y,x,notLt(b,a))))))]),
    intro(apply('nat_factorial_lt_of_lt',[a,b]))))
const one=use('factorial_at_one'),onePos=posSucc(0)
const larger=all(x,imp(F(a,x),lt(1,x)))
const atOne=all(x,imp(F(a,x),eq(x,1)))
lemma('nat_one_lt_factorial',[a],[],iff(larger,lt(1,a)),
  both(intro(['dne',intro(readFact(a,x,conflict(1,x,
    invoke([u],[F(a,u)],lt(1,u),[x]),monoFact(a,1,x,1,notLt(1,a),'hyp',one))))]),
    intro(gen(x,intro(strictFact(1,a,1,x,onePos,'hyp',one))))))
lemma('nat_factorial_eq_one',[a],[],iff(atOne,le(a,1)),
  both(intro(notLt(1,a,intro(readFact(a,x,mp(eq(1,x),
    ne(1,x,strictFact(1,a,1,x,onePos,'hyp',one)),
    sym(invoke([u],[F(a,u)],eq(u,1),[x]))))))),
    intro(gen(x,intro(eqLE(x,1,monoFact(a,1,x,1,'hyp','hyp',one),factPos(a,x)))))))
