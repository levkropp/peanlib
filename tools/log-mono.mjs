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

const [a,b,n,m,z,w,x,y,p,q,t]=vars('larger smaller argument other old new first second p q t')
const leZero=(z,w,e)=>change(t=>le(t,w),0,z,sym(e),zero(w))
const compare=readPower(b,z,x,leLogAt(b,m,w,z,x,notLe(b,1),'hyp','hyp',
  trans(x,n,m,powLEAt(b,n,z,z,x,pos(n),'hyp',refl(z)))))
lemma('log_increasing',[b,n,m,z,w],[le(n,m),L(b,n,z),L(b,m,w)],le(z,w),
  cases(le(z,w),eq(n,0),leZero(z,w,onZero(b,n,z,'hyp')),cases(le(z,w),le(b,1),
    leZero(z,w,logSmall(b,n,z)),compare)))
export const logMono=(b,n,m,z,w,h,g,p)=>apply('log_increasing',[b,n,m,z,w],[h,g,p])
const ordered=(b,a,n,m)=>every([z,w],impl(L(a,n,z),L(b,m,w),le(z,w)))
lemma('nat_log_mono_right',[b,n,m],[le(n,m)],ordered(b,b,n,m),
  gens([z,w],intros(2,logMono(b,n,m,z,w))))

export const powerBaseLE=(b,a,k,x,y,h,p,q)=>{
  const [r,u,v]=vars('index left right')
  return invoke([r,u,v],[P(b,r,u),P(a,r,v)],le(u,v),[k,x,y],[p,q],apply('power_mono_base',[b,a],[h]))
}
const down=readPower(b,z,x,readPower(a,z,y,leLogAt(b,n,w,z,x,'hyp','hyp','hyp',
  trans(x,y,n,powerBaseLE(b,a,z,x,y),powLEAt(a,n,z,z,y,pos(n),'hyp',refl(z))))))
lemma('log_decreasing_base',[a,b,n,z,w],[lt(1,b),le(b,a),L(a,n,z),L(b,n,w)],le(z,w),
  cases(le(z,w),eq(n,0),leZero(z,w,onZero(a,n,z,'hyp')),down))
lemma('nat_log_anti_left',[a,b,n],[lt(1,b),le(b,a)],ordered(b,a,n,n),
  gens([z,w],intros(2,apply('log_decreasing_base',[a,b,n,z,w]))))
lemma('nat_log_mono',[a,b,n,m],[lt(1,b),le(b,a),le(n,m)],ordered(b,a,n,m),
  gens([z,w],intros(2,readLog(b,n,t,trans(z,t,w,apply('log_decreasing_base',[a,b,n,z,t]),
    logMono(b,n,m,t,w))))))

// Successive arguments have distinct logarithms exactly at a new power.
const next=add(n,1)
const conditions=[lt(1,b),neg(eq(n,0))]
const logPair=f=>every([z,w],impl(L(b,n,z),L(b,next,w),f(z,w)))
const hitting=every([p,q],impl(L(b,next,p),P(b,p,q),eq(q,next)))
const hit=invoke([p,q],[L(b,next,p),P(b,p,q)],eq(q,next),[w,x])
const jump=invoke([p,q],[L(b,n,p),L(b,next,q)],lt(p,q),[z,w])
const equal=invoke([p,q],[L(b,n,p),L(b,next,q)],eq(p,q),[z,w])
const up=logMono(b,n,next,z,w,witness(1))
const crossed=(w,x,d)=>eqLE(x,next,powLEAt(b,next,w,w,x,
  change(t=>lt(0,t),s(n),next,'ring',posSucc(n)),'hyp',refl(w)),
  change(t=>le(t,x),s(n),next,'ring',ltPowAt(b,n,z,w,x,'hyp','hyp',d)))
const fromPower=readPower(b,w,x,logLtAt(b,n,z,w,x,pos(n),'hyp','hyp',
  fromEq(s(n),x,via(next,'ring',sym(hit)))))
const toEq=gens([w,x],intros(2,readLog(b,n,z,crossed(w,x,jump))))
lemma('nat_log_lt_log_succ_iff',[b,n],conditions,iff(logPair(lt),hitting),
  both(intro(toEq),intro(gens([z,w],intros(2,fromPower)))))
const exclude=intro(readLog(b,n,z,readLog(b,next,w,mp(eq(z,w),ne(z,w,fromPower),equal))))
const jumpAt=change(t=>lt(z,t),w,p,sameLog(b,next,w,p),'hyp')
const toSame=eqLE(z,w,up,notLt(z,w,intro(mp(hitting,'hyp',
  gens([p,q],intros(2,crossed(p,q,jumpAt)))))))
lemma('nat_log_eq_log_succ_iff',[b,n],conditions,iff(logPair(eq),neg(hitting)),
  both(intro(exclude),intro(gens([z,w],intros(2,toSame)))))
