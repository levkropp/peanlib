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

const [b,n,k,z,w,u,x,y,q,t,m,r]=vars('base argument exponent original reduced difference value second quotient tmp m r')
export const inc=n=>add(n,1)
export const readSub=(a,b,u,body)=>obtain(u,sub(a,b,u),use('sub_total',a,b),body)
export const readQ=(a,b,q,body)=>obtain(q,Q(a,b,q),use('quotient_total',a,b),body)
export const subRebuild=(n,k,u,d,h)=>subEq(n,k,u,
  opposite(n,k,intro(mp(eq(u,0),d,subZero(n,k,u,'hyp',h)))),h)
export const zeroEq=(a,b,p,q)=>via(0,p,sym(q))

// Comparing with a truncated difference only requires a lower bound
// when the number on the left is positive.
const enough=trans(k,add(k,w),z,witness(w))
const total=subEq(z,k,u,enough)
const cancelLeft=cancel(w,u,k,convert(add(w,k),add(u,k),add(k,w),z,'hyp','ring',
  via(add(k,u),sym(total),'ring')))
lemma('le_sub_of_sum_le',[z,k,u,w],[sub(z,k,u),le(add(k,w),z)],le(w,u),cancelLeft)
const xp=powPos(b,k,x,weaken(1,b))
const qp=pos(q,intro(mp(eq(w,0),'hyp',onZero(b,q,w,'hyp'))))
const prodLE=toMul(n,x,q,y,powLEAt(b,q,w,w,y,qp,'hyp',refl(w)),xp)
const expLE=leLogAt(b,n,z,add(k,w),mul(x,y),'hyp','hyp',sumPower(b,k,w,x,y),prodLE)
const push=cases(le(w,u),eq(w,0),change(t=>le(t,u),0,w,sym(),zero(u)),
  readPower(b,w,y,apply('le_sub_of_sum_le',[z,k,u,w],['hyp',expLE])))
const zPow=setPower(b,add(k,u),z,mul(x,y),subRebuild(z,k,u,'hyp'),sumPower(b,k,u,x,y))
const pullProd=powLEAt(b,n,z,z,mul(x,y),pos(n),'hyp',refl(z),zPow)
const pull=cases(le(u,w),eq(u,0),change(t=>le(t,w),0,u,sym(),zero(w)),
  readPower(b,u,y,leLogAt(b,q,w,u,y,'hyp','hyp','hyp',toQuot(n,x,q,y,pullProd,xp))))
const disabled=zeroEq(w,u,logSmall(b,q,w),subZero(z,k,u,
  change(t=>le(t,k),0,z,sym(logSmall(b,n,z)),zero(k))))
const noInput=zeroEq(w,u,onZero(b,q,w,apply('quotient_zero',[x,q],
  [change(t=>Q(t,x,q),n,0,'hyp','hyp')])),subZero(z,k,u,
  change(t=>le(t,k),0,z,sym(onZero(b,n,z,'hyp')),zero(k))))
lemma('nat_log_div_base_pow',[b,n,k,x,q,w,z,u],
  [P(b,k,x),Q(n,x,q),L(b,q,w),L(b,n,z),sub(z,k,u)],eq(w,u),
  cases(eq(w,u),le(b,1),disabled,cases(eq(w,u),eq(n,0),noInput,
    have(lt(1,b),notLe(b,1),eqLE(w,u,push,pull)))))
lemma('nat_log_div_base',[b,n,q,w,z,u],[Q(n,b,q),L(b,q,w),L(b,n,z),sub(z,1,u)],eq(w,u),
  apply('nat_log_div_base_pow',[b,n,1,b,q,w,z,u],[onePower(b)]))

// On and above the base, dividing by b lowers the logarithm by one.
const same=apply('nat_log_div_base',[b,n,q,w,z,u])
lemma('log_division_step',[b,n,q,z,w],[lt(1,b),le(b,n),Q(n,b,q),L(b,n,z),L(b,q,w)],
  eq(z,inc(w)),readSub(z,1,u,via(add(1,u),sym(subEq(z,1,u,logPos(b,n,z))),
    add(1,w),congr(t,add(1,t),u,w,sym(same)),'ring')))
lemma('nat_log_of_one_lt_of_le',[b,n],[lt(1,b),le(b,n)],
  every([z,q,w],impl(L(b,n,z),Q(n,b,q),L(b,q,w),eq(z,inc(w)))),
  gens([z,q,w],intros(3,apply('log_division_step',[b,n,q,z,w]))))

const qb=mul(q,b)
const bounded=convert(qb,n,mul(b,q),n,lowerQ(n,b,q))
const small=zeroEq(w,z,lowLog(b,qb,w,leLt(qb,n,b,bounded)),lowLog(b,n,z))
const qp1=toQuot(n,b,q,1,change(t=>le(t,n),b,mul(b,1),'ring',notLt(n,b)),weaken(1,b))
const large=readLog(b,q,u,via(s(u),sameLog(b,qb,w,s(u),'hyp',logMul(b,q,u,'hyp',qp1)),
  inc(u),'ring',sym(apply('log_division_step',[b,n,q,z,u],['hyp',notLt(n,b)]))))
lemma('nat_log_div_mul_self',[b,n,q,w,z],[Q(n,b,q),L(b,qb,w),L(b,n,z)],eq(w,z),
  cases(eq(w,z),le(b,1),zeroEq(w,z,logSmall(b,qb,w),logSmall(b,n,z)),
    have(lt(1,b),notLe(b,1),cases(eq(w,z),lt(n,b),small,large))))

const span=add(n,b)
const extra=add(add(x,y),mul(x,y))
lemma('sum_le_product',[b,n],[le(2,b),le(2,n)],le(span,mul(b,n)),
  gap(x,2,b,gap(y,2,n,witness(extra,rw(b,add(2,x),sym(),rw(n,add(2,y),sym()))))))
const spanPred=via(add(1,r),'ring',subEq(span,1,r,trans(1,n,span,weaken(1,n),witness(b))))
const over=trans(span,mul(b,n),r,apply('sum_le_product',[b,n]),
  trans(mul(b,n),mul(b,q),r,times(b,b,n,q,refl(b)),lowerQ(r,b,q)))
const reduce=notLe(n,q,intro(conflict(r,span,fromEq(s(r),span,spanPred),over)))
lemma('nat_add_pred_div_lt',[b,n],[lt(1,b),le(2,n)],
  every([r,q],impl(sub(span,1,r),Q(r,b,q),lt(q,n))),gens([r,q],intros(2,reduce)))
