import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {power as P,log as L,clog as C,sub,quotient as Q} from './graphs.mjs'
import {either} from './sequence.mjs'
import {readPower,samePower} from './recursion.mjs'
import {pos,iff,forward,reverse,contradict} from './divisibility.mjs'
import {onePower,powerValue,zeroPower,stepPower,setPower,peelPower,monoPow,nextPower,sumPower} from './power.mjs'
import {powPos} from './fact.mjs'
import {getLog,revealLog,logSmall,logZero,logInput,logValue,aboveLog,belowLog,sameLog,logPower,
  readLog} from './logarithm.mjs'
import {atLog,logAt,powAt,atPower,lowLog,logPos} from './log-base.mjs'
import {onZero,powAtZero,powAtOne,powLEAt,leLogAt,ltPowAt,logLtAt,growsPow} from './log-order.mjs'
import {logMul,ofInterval,bigBase} from './log-interval.mjs'
import {powerBaseLE,logMono} from './log-mono.mjs'
import {subEq,subZero} from './truncated.mjs'
import {qzero,lowerQ,upperQ,toQuot,toMul} from './division.mjs'
import {inc,readSub,readQ,zeroEq,subRebuild} from './log-division.mjs'
import {powerTimes} from './log-powers.mjs'
import {ceilUnit,ceilLow,toCeil,revealCeil,ceilValue,cover,under,ceilLE,ceilLT,sameCeil,readCeil} from './ceiling.mjs'

const [b,n,z,k,r,x,y,t,u]=vars('base input result exponent previous value second t u')
export const ceilAt=(b,n,f)=>{
  const z=v('ceiling')
  return all(z,imp(C(b,n,z),f(z)))
}
export const atCeil=(b,n,f,z,d,p='hyp')=>{
  const t=v('ceiling')
  return invoke([t],[C(b,n,t)],f(t),[z],[d],p)
}
const cLow=ceilAt(b,n,t=>le(t,k)),pHigh=powAt(b,k,t=>le(n,t))
const cHigh=ceilAt(b,n,t=>lt(k,t)),pLow=powAt(b,k,t=>lt(t,n))
const toHigh=gen(x,intro(readCeil(b,n,z,cover(b,n,z,k,x,'hyp','hyp',atCeil(b,n,t=>le(t,k),z)))))
const fromHigh=gen(z,intro(readPower(b,k,x,ceilLE(b,n,z,k,x,'hyp','hyp',atPower(b,k,t=>le(n,t),x)))))
const toLow=gen(x,intro(readCeil(b,n,z,under(b,n,z,k,x,'hyp',atCeil(b,n,t=>lt(k,t),z)))))
const fromLow=gen(z,intro(readPower(b,k,x,ceilLT(b,n,z,k,x,'hyp','hyp','hyp',atPower(b,k,t=>lt(t,n),x)))))
lemma('nat_clog_le_of_le_pow',[b,n,k],[pHigh],cLow,fromHigh)
lemma('nat_pow_lt_of_lt_clog',[b,n,k],[cHigh],pLow,toLow)
lemma('nat_clog_le_iff_le_pow',[b],[lt(1,b)],every([n,k],iff(cLow,pHigh)),
  gens([n,k],both(intro(toHigh),intro(fromHigh))))
lemma('nat_lt_clog_iff_pow_lt',[b],[lt(1,b)],every([n,k],iff(cHigh,pLow)),
  gens([n,k],both(intro(toLow),intro(fromLow))))
lemma('clog_positive',[b,n,z],[lt(1,b),lt(1,n),C(b,n,z)],lt(0,z),
  ceilLT(b,n,z,0,1,'hyp','hyp',use('power_start',b)))
export const ceilPos=(b,n,z,h,g,d)=>apply('clog_positive',[b,n,z],[h,g,d])
lemma('nat_clog_pos',[b,n],[lt(1,b),lt(1,n)],ceilAt(b,n,t=>lt(0,t)),
  gen(z,intro(ceilPos(b,n,z))))
lemma('nat_clog_eq_one',[b,n],[le(2,n),le(n,b)],ceilAt(b,n,t=>eq(t,1)),
  gen(z,intro(eqLE(z,1,ceilLE(b,n,z,1,b,'hyp',onePower(b)),ceilPos(b,n,z,ltLe(1,n,b))))))
const covered=cover(b,x,z,z,y,'hyp','hyp',refl(z))
const earlier=notLt(z,k,intro(readPower(b,z,y,
  conflict(y,x,apply('power_strict_exponent',[b,z,k,y,x]),covered))))
lemma('clog_of_power',[b,k,x,z],[lt(1,b),P(b,k,x),C(b,x,z)],eq(z,k),
  eqLE(z,k,ceilLE(b,x,z,k,x,'hyp','hyp',refl(x)),earlier))
lemma('nat_clog_pow',[b,k],[lt(1,b)],every([x,z],impl(P(b,k,x),C(b,x,z),eq(z,k))),
  gens([x,z],intros(2,apply('clog_of_power',[b,k,x,z]))))
lemma('nat_le_pow_clog',[b],[lt(1,b)],every([n,z,x],impl(C(b,n,z),P(b,z,x),le(n,x))),
  gens([n,z,x],intros(2,cover(b,n,z,z,x,'hyp','hyp',refl(z)))))
const atPred=fromEq(s(r),z,via(add(1,r),'ring',subEq(z,1,r,ceilPos(b,n,z))))
lemma('nat_pow_pred_clog_lt_self',[b],[lt(1,b)],
  all(n,imp(lt(1,n),every([z,r,x],impl(C(b,n,z),sub(z,1,r),P(b,r,x),lt(x,n))))),
  gen(n,intro(gens([z,r,x],intros(3,under(b,n,z,r,x,'hyp',atPred))))))
