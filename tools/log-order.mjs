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

const [b,n,z,k,x,y,t,r]=vars('base argument result exponent value next temporary other')
export const onZero=(b,n,z,h,d)=>logZero(b,z,logInput(b,n,0,z,h,d))
export const powAtZero=(b,k,x,h,p)=>zeroPower(b,x,setPower(b,k,0,x,h,p))
export const powAtOne=(b,k,x,h,p)=>samePower(b,1,x,b,setPower(b,k,1,x,h,p),onePower(b))
const first=apply('rp_zero_equal',[k],[change(t=>le(k,t),z,0,logSmall(b,n,z),'hyp')])
const toOne=change(t=>le(t,n),1,x,sym(powAtZero(b,k,x,first)),'hyp')
const bp=weaken(1,b)
lemma('pow_le_at_log',[b,n,z,k,x],[lt(0,n),L(b,n,z),le(k,z),P(b,k,x)],le(x,n),
  cases(le(x,n),le(b,1),toOne,belowLog(b,n,z,k,x,notLe(b,1))))
export const powLEAt=(b,n,z,k,x,h,g,p,q)=>apply('pow_le_at_log',[b,n,z,k,x],[h,g,p,q])
const xpos=powPos(b,k,x,bp)
lemma('le_log_at_pow',[b,n,z,k,x],[lt(1,b),L(b,n,z),P(b,k,x),le(x,n)],le(k,z),
  notLt(z,k,intro(conflict(n,x,aboveLog(b,n,z,k,x,'hyp',ltLe(0,x,n,xpos))))))
export const leLogAt=(b,n,z,k,x,h,g,p,q)=>apply('le_log_at_pow',[b,n,z,k,x],[h,g,p,q])
lemma('lt_pow_at_log',[b,n,z,k,x],[lt(1,b),L(b,n,z),lt(z,k),P(b,k,x)],lt(n,x),
  notLe(x,n,intro(conflict(z,k,'hyp',leLogAt(b,n,z,k,x)))))
export const ltPowAt=(b,n,z,k,x,h,g,p,q)=>apply('lt_pow_at_log',[b,n,z,k,x],[h,g,p,q])
lemma('log_lt_at_pow',[b,n,z,k,x],[lt(0,n),L(b,n,z),P(b,k,x),lt(n,x)],lt(z,k),
  notLe(k,z,intro(conflict(n,x,'hyp',powLEAt(b,n,z,k,x)))))
export const logLtAt=(b,n,z,k,x,h,g,p,q)=>apply('log_lt_at_pow',[b,n,z,k,x],[h,g,p,q])

const nz=neg(eq(n,0))
const lLow=logAt(b,n,t=>le(k,t)),pLow=powAt(b,k,t=>le(t,n))
const lHigh=logAt(b,n,t=>lt(t,k)),pHigh=powAt(b,k,t=>lt(n,t))
const pullLow=gen(x,intro(readLog(b,n,z,powLEAt(b,n,z,k,x,pos(n),'hyp',atLog(b,n,t=>le(k,t),z)))))
const pushLow=gen(z,intro(readPower(b,k,x,leLogAt(b,n,z,k,x,'hyp','hyp','hyp',atPower(b,k,t=>le(t,n),x)))))
const pushHigh=gen(x,intro(readLog(b,n,z,ltPowAt(b,n,z,k,x,'hyp','hyp',atLog(b,n,t=>lt(t,k),z)))))
const pullHigh=gen(z,intro(readPower(b,k,x,logLtAt(b,n,z,k,x,pos(n),'hyp','hyp',atPower(b,k,t=>lt(n,t),x)))))
lemma('nat_pow_le_of_le_log',[b,k,n],[nz,lLow],pLow,pullLow)
lemma('nat_le_log_of_pow_le',[b,k,n],[lt(1,b),pLow],lLow,pushLow)
lemma('nat_lt_pow_of_log_lt',[b,k,n],[lt(1,b),lHigh],pHigh,pushHigh)
lemma('nat_log_lt_of_lt_pow',[b,k,n],[nz,pHigh],lHigh,pullHigh)
lemma('nat_log_lt_of_lt_pow_prime',[b,k,n],[neg(eq(k,0)),pHigh],lHigh,
  cases(lHigh,eq(n,0),
    gen(z,intro(change(t=>lt(t,k),0,z,sym(onZero(b,n,z,'hyp')),pos(k)))),pullHigh))
lemma('nat_le_log_iff_pow_le',[b],[lt(1,b)],every([k,n],imp(nz,iff(lLow,pLow))),
  gens([k,n],intro(both(intro(pullLow),intro(pushLow)))))
lemma('nat_log_lt_iff_lt_pow',[b],[lt(1,b)],every([k,n],imp(nz,iff(lHigh,pHigh))),
  gens([k,n],intro(both(intro(pushHigh),intro(pullHigh)))))
lemma('nat_pow_log_le_self',[b,n],[nz],every([z,x],impl(L(b,n,z),P(b,z,x),le(x,n))),
  gens([z,x],intros(2,powLEAt(b,n,z,z,x,pos(n),'hyp',refl(z)))))
lemma('nat_lt_pow_succ_log_self',[b],[lt(1,b)],
  every([n,z,x],impl(L(b,n,z),P(b,s(z),x),lt(n,x))),
  gens([n,z,x],intros(2,ltPowAt(b,n,z,s(z),x,'hyp','hyp',refl(s(z))))))
const valueAtZero=powAtZero(b,z,x,onZero(b,n,z,'hyp'))
lemma('nat_pow_log_le_add_one',[b,n,z,x],[L(b,n,z),P(b,z,x)],le(x,add(n,1)),
  cases(le(x,add(n,1)),eq(n,0),fromEq(x,add(n,1),via(1,valueAtZero,rw(n,0,'hyp'))),
    trans(x,n,add(n,1),powLEAt(b,n,z,z,x,pos(n),'hyp',refl(z)),witness(1))))

// Exponential growth by at least one at every step.
const start=gen(x,intro(change(t=>lt(0,t),1,x,sym(zeroPower(b,x)),refl(1))))
const grows=apply('power_strict_exponent',[b,n,s(n),y,x],['hyp',refl(s(n))])
const inc=invoke([t],[P(b,n,t)],lt(n,t),[y])
lemma('self_lt_power',[b],[lt(1,b)],all(n,powAt(b,n,t=>lt(n,t))),
  induct(n,start,gen(x,intro(readPower(b,n,y,leLt(s(n),y,x,inc,grows))))))
export const growsPow=(b,n,x,h,d)=>invoke([vIndex,vValue],[P(b,vIndex,vValue)],lt(vIndex,vValue),
  [n,x],[d],apply('self_lt_power',[b],[h]))
const [vIndex,vValue]=vars('growthIndex growthValue')
const positive=readPower(b,n,x,logLtAt(b,n,z,n,x,'hyp','hyp','hyp',growsPow(b,n,x,notLe(b,1))))
lemma('log_lt_argument',[b,n,z],[lt(0,n),L(b,n,z)],lt(z,n),
  cases(lt(z,n),le(b,1),change(t=>lt(t,n),0,z,sym(logSmall(b,n,z)),'hyp'),positive))
lemma('nat_log_lt_self',[b,n],[nz],logAt(b,n,t=>lt(t,n)),
  gen(z,intro(apply('log_lt_argument',[b,n,z],[pos(n)]))))
lemma('nat_log_le_self',[b,n,z],[L(b,n,z)],le(z,n),
  cases(le(z,n),eq(n,0),fromEq(z,n,via(0,onZero(b,n,z,'hyp'),sym())),
    weaken(z,n,apply('log_lt_argument',[b,n,z],[pos(n)]))))
