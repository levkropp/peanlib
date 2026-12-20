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
import {ceilAt,atCeil,ceilPos} from './ceiling-power.mjs'

// If t+1 = n+b and b>0, floor(t/b) is the least q with n ≤ b*q.
const [b,n,t,q,x,z,w,k,u,y,r,m]=vars('base input offset quotient value result other exponent predecessor power r m')
const span=add(n,b)
const edges=[lt(0,b),eq(s(t),span),Q(t,b,q)]
const upper=convert(span,add(mul(b,q),b),s(t),mul(b,s(q)),upperQ(t,b,q),sym())
lemma('rounded_division_covers',[n,b,t,q],edges,le(n,mul(b,q)),cancel(n,mul(b,q),b,upper))
const before=convert(s(t),mul(b,s(x)),span,add(mul(b,x),b),plus(n,mul(b,x),b,b,'hyp',refl(b)),'hyp')
const excess=trans(mul(b,s(x)),mul(b,q),t,times(b,b,s(x),q,refl(b)),lowerQ(t,b,q))
lemma('rounded_division_least',[n,b,t,q,x],[...edges,le(n,mul(b,x))],le(q,x),
  notLt(x,q,intro(conflict(t,mul(b,s(x)),before,excess))))
export const roundCovers=(n,b,t,q,h,d,p)=>apply('rounded_division_covers',[n,b,t,q],[h,d,p])
export const roundLeast=(n,b,t,q,x,h,d,p,r)=>apply('rounded_division_least',[n,b,t,q,x],[h,d,p,r])

const bp=weaken(1,b)
const offset=via(add(1,t),'ring',subEq(span,1,t,trans(1,n,span,weaken(1,n),witness(b))))
const xIsPower=stepPower(b,w,x)
const getUpper=cover(b,q,w,w,x,'hyp','hyp',refl(w))
const bound=trans(n,mul(b,q),mul(x,b),roundCovers(n,b,t,q,bp,offset),
  convert(mul(b,q),mul(x,b),mul(b,q),mul(b,x),times(b,b,q,x,refl(b),getUpper)))
const climb=readPower(b,w,x,ceilLE(b,n,z,s(w),mul(x,b),'hyp',xIsPower,bound))
const step=setPower(b,s(r),z,mul(x,b),sym(),stepPower(b,r,x))
const powerCovers=change(t=>le(n,t),mul(x,b),mul(b,x),'ring',cover(b,n,z,z,mul(x,b),'hyp','hyp',refl(z),step))
const down=ceilLE(b,q,w,r,x,'hyp','hyp',roundLeast(n,b,t,q,x,bp,offset,'hyp',powerCovers))
const descend=obtain(r,eq(z,s(r)),posPred(z,ceilPos(b,n,z)),
  readPower(b,r,x,change(t=>le(s(w),t),s(r),z,sym(),succLe(w,r,down))))
const result=every([z,t,q,w],impl(C(b,n,z),sub(span,1,t),Q(t,b,q),C(b,q,w),eq(z,inc(w))))
lemma('nat_clog_of_one_lt',[b,n],[lt(1,b),lt(1,n)],result,
  gens([z,t,q,w],intros(4,via(s(w),eqLE(z,s(w),climb,descend),'ring'))))
lemma('nat_clog_of_two_le',[b,n],[lt(1,b),le(2,n)],result,apply('nat_clog_of_one_lt',[b,n]))

// Change of base for a power b^k. Handle k=0 before dividing.
const offset2=add(z,u)
const successor=via(add(z,add(1,u)),'ring',congr(m,add(z,m),add(1,u),k,subEq(k,1,u,pos(k))))
const kp=pos(k)
const ready=roundCovers(z,k,offset2,q,kp,successor)
const upperExp=readPower(x,q,y,ceilLE(x,n,w,q,y,'hyp','hyp',
  cover(b,n,z,mul(k,q),y,'hyp','hyp',ready,powerTimes(b,k,q,x,y))))
const big=apply('power_strict_exponent',[b,0,k,1,x],['hyp',kp,use('power_start',b)])
const lowerExp=readPower(x,w,y,roundLeast(z,k,offset2,q,w,kp,successor,'hyp',
  ceilLE(b,n,z,mul(k,w),y,'hyp',powerTimes(b,k,w,x,y),cover(x,n,w,w,y,big,'hyp',refl(w)))))
const noExp=zeroEq(w,q,ceilUnit(x,n,w,fromEq(x,1,powAtZero(b,k,x,'hyp'))),qzero(offset2,k,q,'hyp'))
const zeroMin=roundLeast(z,k,offset2,q,0,kp,successor,'hyp',
  fromEq(z,mul(k,0),via(0,ceilUnit(b,n,z),'ring')))
const noBase=zeroEq(w,q,ceilUnit(x,n,w,powerBaseLE(b,1,k,x,1,'hyp','hyp',use('power_one_base',k))),
  apply('rp_zero_equal',[q],[zeroMin]))
lemma('nat_clog_pow_left',[b,k,n,x,w,z,u,q],[P(b,k,x),C(x,n,w),C(b,n,z),sub(k,1,u),Q(offset2,k,q)],
  eq(w,q),cases(eq(w,q),eq(k,0),noExp,cases(eq(w,q),le(b,1),noBase,
    have(lt(1,b),notLe(b,1),eqLE(w,q,upperExp,lowerExp)))))
