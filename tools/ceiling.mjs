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

// Ceiling is the least exponent covering n, with a zero convention
// at small inputs. The predecessor bounds are strict on the left.
const [b,n,z,w,k,x,y,q,r,t,j]=vars('base input output second exponent value power previous r temp j')
const lower=(b,n,z,q,x)=>[eq(s(q),z),P(b,q,x),lt(x,n),le(n,mul(x,b))]
const band=(b,n,z)=>{
  const [k,y]=vars('exponent value')
  return exists([k,y],conj(...lower(b,n,z,k,y)))
}
const zeros=(t,z)=>imp(le(t,1),eq(z,0))
const strictBand=(b,n,z)=>impl(lt(1,b),lt(1,n),band(b,n,z))
lemma('clog_small_base',[b,n],[le(b,1)],C(b,n,0),
  pack(intro('rfl'),intro('rfl'),intros(2,absurd(conflict(1,b)))))
lemma('clog_small_input',[b,n],[le(n,1)],C(b,n,0),
  pack(intro('rfl'),intro('rfl'),intros(2,absurd(conflict(1,n)))))
lemma('clog_on_small_base',[b,n,z],[le(b,1),C(b,n,z)],eq(z,0),
  mp(le(b,1),left(and(zeros(n,z),strictBand(b,n,z)))))
lemma('clog_on_small_input',[b,n,z],[le(n,1),C(b,n,z)],eq(z,0),
  mp(le(n,1),left(strictBand(b,n,z),right(zeros(b,z)))))
export const ceilUnit=(b,n,z,h,d)=>apply('clog_on_small_base',[b,n,z],[h,d])
export const ceilLow=(b,n,z,h,d)=>apply('clog_on_small_input',[b,n,z],[h,d])
lemma('clog_from_bounds',[b,n,q,x],[lt(1,b),lt(1,n),P(b,q,x),lt(x,n),le(n,mul(x,b))],C(b,n,s(q)),
  pack(intro(absurd(conflict(1,b))),intro(absurd(conflict(1,n))),
    intros(2,witnesses([q,x],pack('rfl','hyp','hyp','hyp')))))
export const toCeil=(b,n,q,x,h,g,p,d,e)=>apply('clog_from_bounds',[b,n,q,x],[h,g,p,d,e])
lemma('clog_bounds',[b,n,z],[lt(1,b),lt(1,n),C(b,n,z)],band(b,n,z),
  ap(right(zeros(n,z),right(zeros(b,z))),[lt(1,b)],[lt(1,n)]))
export const revealCeil=(b,n,z,q,x,d,h,g,p)=>obtainAll([q,x],conj(...lower(b,n,z,q,x)),
  apply('clog_bounds',[b,n,z],[h,g,p]),unpack(lower(b,n,z,q,x),'hyp',d))
export const ceilValue=(b,n,z,w,e,d='hyp')=>change(t=>C(b,n,t),z,w,e,d)

const bp=weaken(1,b)
const high=revealCeil(b,n,z,q,y,trans(n,mul(y,b),x,'hyp',monoPow(b,s(q),k,mul(y,b),x,bp,
  change(t=>le(t,k),z,s(q),sym(),'hyp'),stepPower(b,q,y))),'hyp',notLe(n,1))
lemma('le_power_at_clog',[b,n,z,k,x],[lt(1,b),C(b,n,z),le(z,k),P(b,k,x)],le(n,x),
  cases(le(n,x),le(n,1),trans(n,1,x,'hyp',powPos(b,k,x,bp)),high))
export const cover=(b,n,z,k,x,h,c,l,p)=>apply('le_power_at_clog',[b,n,z,k,x],[h,c,l,p])
const bad=h=>absurd(conflict(k,z,'hyp',change(t=>le(t,k),0,z,sym(h),zero(k))))
const prevLe=unsucc(k,q,change(t=>lt(k,t),z,s(q),sym(),'hyp'))
const low=have(lt(1,b),notLe(b,1),revealCeil(b,n,z,q,y,
  leLt(x,y,n,monoPow(b,k,q,x,y,bp,prevLe)),'hyp',notLe(n,1)))
lemma('power_lt_at_clog',[b,n,z,k,x],[C(b,n,z),lt(k,z),P(b,k,x)],lt(x,n),
  cases(lt(x,n),le(b,1),bad(ceilUnit(b,n,z)),cases(lt(x,n),le(n,1),bad(ceilLow(b,n,z)),low)))
export const under=(b,n,z,k,x,c,h,p)=>apply('power_lt_at_clog',[b,n,z,k,x],[c,h,p])
lemma('clog_le_at_power',[b,n,z,k,x],[C(b,n,z),P(b,k,x),le(n,x)],le(z,k),
  notLt(k,z,intro(conflict(x,n,under(b,n,z,k,x)))))
export const ceilLE=(b,n,z,k,x,c,p,l)=>apply('clog_le_at_power',[b,n,z,k,x],[c,p,l])
lemma('lt_clog_at_power',[b,n,z,k,x],[lt(1,b),C(b,n,z),P(b,k,x),lt(x,n)],lt(k,z),
  notLe(z,k,intro(conflict(x,n,'hyp',cover(b,n,z,k,x)))))
export const ceilLT=(b,n,z,k,x,h,c,p,l)=>apply('lt_clog_at_power',[b,n,z,k,x],[h,c,p,l])

const order=(z,w)=>readPower(b,w,x,ceilLE(b,n,z,w,x,'hyp','hyp',cover(b,n,w,w,x,'hyp','hyp',refl(w))))
lemma('clog_unique',[b,n,z,w],[C(b,n,z),C(b,n,w)],eq(z,w),
  cases(eq(z,w),le(b,1),zeroEq(z,w,ceilUnit(b,n,z),ceilUnit(b,n,w)),
    have(lt(1,b),notLe(b,1),eqLE(z,w,order(z,w),order(w,z)))))
export const sameCeil=(b,n,z,w,p,q)=>apply('clog_unique',[b,n,z,w],[p,q])

// For n > 1 reuse the lower logarithm of n − 1.
const oldPositive=unsucc(1,r,change(t=>le(2,t),n,s(r),'hyp','hyp'))
const next=toCeil(b,n,q,x,'hyp','hyp','hyp',change(t=>lt(x,t),s(r),n,sym(),succLe(x,r)),
  change(t=>le(t,mul(x,b)),s(r),n,sym(),'hyp'))
const general=have(lt(1,b),notLe(b,1),have(lt(1,n),notLe(n,1),
  obtain(r,eq(n,s(r)),posPred(n,weaken(1,n)),readLog(b,r,q,
    revealLog(b,r,q,x,witness(s(q),next),'hyp',oldPositive)))))
const existsCeil=ex(z,C(b,n,z))
lemma('clog_total',[b,n],[],existsCeil,cases(existsCeil,le(b,1),witness(0,apply('clog_small_base',[b,n])),
  cases(existsCeil,le(n,1),witness(0,apply('clog_small_input',[b,n])),general)))
export const readCeil=(b,n,z,d)=>obtain(z,C(b,n,z),use('clog_total',b,n),d)

lemma('nat_clog_of_left_le_one',[b],[le(b,1)],every([n,z],imp(C(b,n,z),eq(z,0))),
  gens([n,z],intro(ceilUnit(b,n,z))))
lemma('nat_clog_of_right_le_one',[n],[le(n,1)],every([b,z],imp(C(b,n,z),eq(z,0))),
  gens([b,z],intro(ceilLow(b,n,z))))
for(const [name,h,d] of [['zero',0,zero(1)],['one',1,refl(1)]]){
  lemma('nat_clog_'+name+'_left',[n,z],[C(h,n,z)],eq(z,0),ceilUnit(h,n,z,d))
  lemma('nat_clog_'+name+'_right',[b,z],[C(b,h,z)],eq(z,0),ceilLow(b,h,z,d))
}
