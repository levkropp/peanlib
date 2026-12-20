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

const [b,n,z,w,x,y,k,t,p,u]=vars('base argument exponent other value second index bound placeholder u')

export const logAt=(b,n,f)=>{
  const z=v('log')
  return all(z,imp(L(b,n,z),f(z)))
}
export const powAt=(b,n,f)=>{
  const z=v('power')
  return all(z,imp(P(b,n,z),f(z)))
}
export const atLog=(b,n,f,z,d,p='hyp')=>{
  const t=v('log')
  return invoke([t],[L(b,n,t)],f(t),[z],[d],p)
}
export const atPower=(b,n,f,z,d,p='hyp')=>{
  const t=v('power')
  return invoke([t],[P(b,n,t)],f(t),[z],[d],p)
}
export const lowLog=(b,n,z,h,p)=>sameLog(b,n,z,0,p,apply('log_below_base',[b,n],[h]))
const low=z=>eq(z,0),positive=z=>lt(0,z)
lemma('nat_log_of_left_le_one',[b],[le(b,1)],every([n,z],imp(L(b,n,z),low(z))),
  gens([n,z],intro(logSmall(b,n,z))))
lemma('nat_log_of_lt',[b,n],[lt(n,b)],logAt(b,n,low),gen(z,intro(lowLog(b,n,z))))
lemma('nat_log_zero_left',[n,z],[L(0,n,z)],low(z),logSmall(0,n,z,zero(1)))
lemma('nat_log_zero_right',[b,z],[L(b,0,z)],low(z),logZero(b,z))
lemma('nat_log_one_left',[n,z],[L(1,n,z)],low(z),logSmall(1,n,z,refl(1)))
lemma('nat_log_one_right',[b,z],[L(b,1,z)],low(z),
  cases(low(z),le(b,1),logSmall(b,1,z),lowLog(b,1,z,notLe(b,1))))
lemma('mathlib_meta_norm_num_nat_log_zero',[n,z],[L(0,n,z)],low(z),apply('nat_log_zero_left',[n,z]))
lemma('mathlib_meta_norm_num_nat_log_one',[n,z],[L(1,n,z)],low(z),apply('nat_log_one_left',[n,z]))

const ordered=and(le(b,n),lt(1,b))
const smallExcludes=(z,e,p)=>mp(eq(0,z),ne(0,z,p),sym(e))
const zpos=atLog(b,n,positive,z)
const basePos=notLe(b,1,intro(smallExcludes(z,logSmall(b,n,z),zpos)))
const geBase=notLt(n,b,intro(smallExcludes(z,lowLog(b,n,z),zpos)))
const need=readLog(b,n,z,both(geBase,basePos))
const first=aboveLog(b,n,z,1,b,'hyp',trans(1,b,n,weaken(1,b)),'hyp',succLe(z,0),onePower(b))
lemma('log_positive',[b,n,z],[lt(1,b),le(b,n),L(b,n,z)],lt(0,z),
  notLe(z,0,intro(conflict(n,b,first))))
export const logPos=(b,n,z,h,g,d)=>apply('log_positive',[b,n,z],[h,g,d])
lemma('nat_log_pos',[b,n],[lt(1,b),le(b,n)],logAt(b,n,positive),gen(z,intro(logPos(b,n,z))))
lemma('nat_log_pos_iff',[b,n],[],iff(logAt(b,n,positive),ordered),
  both(intro(need),intro(apply('nat_log_pos',[b,n],[right(le(b,n)),left(lt(1,b))]))))
const force=readLog(b,n,z,smallExcludes(z,atLog(b,n,low,z),logPos(b,n,z,'hyp',notLt(n,b))))
const byCase=cases(low(z),lt(n,b),lowLog(b,n,z),logSmall(b,n,z,mp(neg(lt(n,b)),'hyp')))
lemma('nat_log_eq_zero_iff',[b,n],[],iff(logAt(b,n,low),either(lt(n,b),le(b,1))),
  both(intro(intro(notLt(1,b,intro(force)))),intro(gen(z,intro(byCase)))))
lemma('nat_log_pow',[b],[lt(1,b)],every([k,x,z],impl(P(b,k,x),L(b,x,z),eq(z,k))),
  gens([k,x,z],intros(2,sameLog(b,x,z,k,'hyp',logPower(b,k,x)))))
lemma('nat_log2_eq_log_two',[n,z,w],[L(2,n,z),L(2,n,w)],eq(z,w),sameLog(2,n,z,w))
