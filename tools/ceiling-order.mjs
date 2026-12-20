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

const [a,b,n,m,z,w,x,y,p,q,t]=vars('larger smaller argument target old new first second p q t')
const atZero=(z,w,e)=>change(t=>le(t,w),0,z,sym(e),zero(w))
const forwardLe=readPower(b,w,x,ceilLE(b,n,z,w,x,'hyp','hyp',
  trans(n,m,x,'hyp',cover(b,m,w,w,x,notLe(b,1),'hyp',refl(w)))))
lemma('clog_increasing',[b,n,m,z,w],[le(n,m),C(b,n,z),C(b,m,w)],le(z,w),
  cases(le(z,w),le(b,1),atZero(z,w,ceilUnit(b,n,z)),forwardLe))
export const ceilMono=(b,n,m,z,w,h,d,e)=>apply('clog_increasing',[b,n,m,z,w],[h,d,e])
const ordered=(b,a,n,m)=>every([z,w],impl(C(a,n,z),C(b,m,w),le(z,w)))
lemma('nat_clog_mono_right',[b,n,m],[le(n,m)],ordered(b,b,n,m),
  gens([z,w],intros(2,ceilMono(b,n,m,z,w))))
const anti=readPower(a,w,y,readPower(b,w,x,ceilLE(a,n,z,w,y,'hyp','hyp',
  trans(n,x,y,cover(b,n,w,w,x,'hyp','hyp',refl(w)),powerBaseLE(b,a,w,x,y)))))
lemma('clog_decreasing_base',[a,b,n,z,w],[lt(1,b),le(b,a),C(a,n,z),C(b,n,w)],le(z,w),anti)
lemma('nat_clog_anti_left',[a,b,n],[lt(1,b),le(b,a)],ordered(b,a,n,n),
  gens([z,w],intros(2,apply('clog_decreasing_base',[a,b,n,z,w]))))
lemma('nat_clog_mono',[a,b,n,m],[lt(1,b),le(b,a),le(n,m)],ordered(b,a,n,m),
  gens([z,w],intros(2,readCeil(b,n,t,trans(z,t,w,apply('clog_decreasing_base',[a,b,n,z,t]),
    ceilMono(b,n,m,t,w))))))
const between=notLt(w,z,intro(readPower(b,z,x,readPower(b,w,y,
  conflict(y,x,apply('power_strict_exponent',[b,w,z,y,x],[notLe(b,1)]),
    trans(x,n,y,powLEAt(b,n,z,z,x,pos(n),'hyp',refl(z)),
      cover(b,n,w,w,y,notLe(b,1),'hyp',refl(w))))))))
lemma('nat_log_le_clog',[b,n,z,w],[L(b,n,z),C(b,n,w)],le(z,w),
  cases(le(z,w),le(b,1),atZero(z,w,logSmall(b,n,z)),
    cases(le(z,w),eq(n,0),atZero(z,w,onZero(b,n,z,'hyp')),between)))

// The upper logarithm increases after a power, the lower one at a power.
const next=inc(n)
const consecutive=f=>every([z,w],impl(C(b,n,z),C(b,next,w),f(z,w)))
const hitting=every([p,q],impl(C(b,n,p),P(b,p,q),eq(q,n)))
const hit=invoke([p,q],[C(b,n,p),P(b,p,q)],eq(q,n),[z,x])
const jump=invoke([p,q],[C(b,n,p),C(b,next,q)],lt(p,q),[z,w])
const equal=invoke([p,q],[C(b,n,p),C(b,next,q)],eq(p,q),[z,w])
const up=ceilMono(b,n,next,z,w,witness(1))
const crossed=(z,x,d)=>eqLE(x,n,
  unsucc(x,n,change(t=>lt(x,t),next,s(n),'ring',under(b,next,w,z,x,'hyp',d))),
  cover(b,n,z,z,x,'hyp','hyp',refl(z)))
const fromPower=readPower(b,z,x,ceilLT(b,next,w,z,x,'hyp','hyp','hyp',fromEq(s(x),next,rw(x,n,hit))))
const toEq=gens([z,x],intros(2,readCeil(b,next,w,crossed(z,x,jump))))
lemma('nat_clog_lt_clog_succ_iff',[b,n],[lt(1,b)],iff(consecutive(lt),hitting),
  both(intro(toEq),intro(gens([z,w],intros(2,fromPower)))))
const exclude=intro(readCeil(b,n,z,readCeil(b,next,w,mp(eq(z,w),ne(z,w,fromPower),equal))))
const jumpAt=change(t=>lt(t,w),z,p,sameCeil(b,n,z,p),'hyp')
const toSame=eqLE(z,w,up,notLt(z,w,intro(mp(hitting,'hyp',
  gens([p,q],intros(2,crossed(p,q,jumpAt)))))))
lemma('nat_clog_eq_clog_succ_iff',[b,n],[lt(1,b)],iff(consecutive(eq),neg(hitting)),
  both(intro(exclude),intro(gens([z,w],intros(2,toSame)))))
