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
import {inc,readSub,readQ,zeroEq} from './log-division.mjs'

const [b,n,k,x,y,w,z,q,t,h,j]=vars('base argument exponent value second result original quotient temporary h j')
export const powerTimes=(b,k,w,x,y,p,d)=>{
  const [i,t]=vars('exponent value')
  return invoke([i,t],[P(x,i,t)],P(b,mul(k,i),t),[w,y],[d],apply('power_mul_exponents',[b,k,x],[p]))
}
const xp=apply('power_strict_exponent',[b,0,k,1,x],['hyp',pos(k),use('power_start',b)])
const first=readPower(x,w,y,toQuot(z,k,q,w,leLogAt(b,n,z,mul(k,w),y,'hyp','hyp',
  powerTimes(b,k,w,x,y),powLEAt(x,n,w,w,y,pos(n),'hyp',refl(w))),pos(k)))
const second=readPower(x,q,y,leLogAt(x,n,w,q,y,xp,'hyp','hyp',
  powLEAt(b,n,z,mul(k,q),y,pos(n),'hyp',lowerQ(z,k,q),powerTimes(b,k,q,x,y))))
const zeroExp=zeroEq(w,q,logSmall(x,n,w,fromEq(x,1,powAtZero(b,k,x,'hyp'))),qzero(z,k,q,'hyp'))
const empty=nz=>apply('quotient_zero',[k,q],[change(t=>Q(t,k,q),z,0,nz,'hyp')])
const emptyArg=zeroEq(w,q,onZero(x,n,w,'hyp'),empty(onZero(b,n,z,'hyp')))
const unit=powerBaseLE(b,1,k,x,1,'hyp','hyp',use('power_one_base',k))
const unitBase=zeroEq(w,q,logSmall(x,n,w,unit),empty(logSmall(b,n,z)))
lemma('nat_log_pow_left',[b,k,n,x,w,z,q],[P(b,k,x),L(x,n,w),L(b,n,z),Q(z,k,q)],eq(w,q),
  cases(eq(w,q),eq(k,0),zeroExp,cases(eq(w,q),eq(n,0),emptyArg,cases(eq(w,q),le(b,1),unitBase,
    have(lt(1,b),notLe(b,1),eqLE(w,q,first,second))))))

// The finite fuel bound also appears as a private source theorem.
const range=powAt(b,inc(k),t=>lt(n,t))
const bad=atPower(b,inc(k),t=>lt(n,t),b,setPower(b,1,inc(k),b,sym(rw(k,0,'hyp')),onePower(b)))
const nz=intro(conflict(n,b,bad))
const twice=mul(2,k),sq=mul(b,b)
const enough=convert(inc(k),twice,inc(k),add(k,k),plus(k,k,1,k,refl(k),pos(k,nz)))
const next=powerTimes(b,2,k,sq,y,use('power_at_two',b))
const advance=readPower(b,inc(k),x,ltLe(n,x,y,atPower(b,inc(k),t=>lt(n,t),x),
  monoPow(b,inc(k),twice,x,y,weaken(1,b),enough,'hyp',next)))
lemma('nat_log_fuel_bound',[n,b,k],[lt(1,b),range,le(b,n)],powAt(sq,k,t=>lt(n,t)),gen(y,intro(advance)))
