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

// The lower logarithm is the largest exponent z with b^z ≤ n.
// For n = 0 or b ≤ 1 the chosen value is zero.
const [b,n,z,w,x,y,k,t,p,u]=vars('base argument exponent other value second index bound placeholder u')
const edge=(b,n,z,t)=>[P(b,z,t),le(t,n),lt(n,mul(t,b))]
const hit=(b,n,z)=>{
  const a=v('value')
  return ex(a,conj(...edge(b,n,z,a)))
}
const clause=(b,n,z)=>[imp(le(b,1),eq(z,0)),imp(eq(n,0),eq(z,0)),impl(lt(1,b),lt(0,n),hit(b,n,z))]
const smaller=absurd(conflict(1,b))
const empty=absurd(conflict(0,n,'hyp',fromEq(n,0,'hyp')))
lemma('log_small_base',[b,n],[le(b,1)],L(b,n,0),
  pack(intro('rfl'),intro('rfl'),intros(2,smaller)))
lemma('log_at_zero',[b],[],L(b,0,0),
  pack(intro('rfl'),intro('rfl'),intros(2,absurd(conflict(0,0,'hyp',refl(0))))))
lemma('log_below_base',[b,n],[lt(n,b)],L(b,n,0),
  pack(intro('rfl'),intro('rfl'),intros(2,witness(1,pack(use('power_start',b),'hyp',
    change(t=>lt(n,t),b,mul(1,b),'ring','hyp'))))))
lemma('log_of_bounds',[b,n,z,x],[lt(1,b),lt(0,n),...edge(b,n,z,x)],L(b,n,z),
  pack(intro(smaller),intro(empty),intros(2,witness(x,pack('hyp','hyp','hyp')))))
export const getLog=(b,n,z,x,h,g,p,q,r)=>apply('log_of_bounds',[b,n,z,x],[h,g,p,q,r])
const [small,emptyInput,regular]=clause(b,n,z)
lemma('log_on_small_base',[b,n,z],[le(b,1),L(b,n,z)],eq(z,0),
  mp(le(b,1),left(and(emptyInput,regular))))
lemma('log_on_zero',[b,z],[L(b,0,z)],eq(z,0),mp(eq(0,0),
  left(clause(b,0,z)[2],right(small)),'rfl'))
lemma('log_bounds',[b,n,z],[lt(1,b),lt(0,n),L(b,n,z)],hit(b,n,z),
  ap(right(emptyInput,right(small)),[lt(1,b)],[lt(0,n)]))
export const revealLog=(b,n,z,x,d,h,g,p)=>obtain(x,conj(...edge(b,n,z,x)),
  apply('log_bounds',[b,n,z],[h,g,p]),unpack(edge(b,n,z,x),'hyp',d))
export const logSmall=(b,n,z,h,p)=>apply('log_on_small_base',[b,n,z],[h,p])
export const logZero=(b,z,p)=>apply('log_on_zero',[b,z],[p])
export const logInput=(b,n,m,z,e,p='hyp')=>change(t=>L(b,t,z),n,m,e,p)
export const logValue=(b,n,z,w,e,p='hyp')=>change(t=>L(b,n,t),z,w,e,p)
const bp=weaken(1,b)
const upper=ltLe(n,mul(t,b),x,'hyp',monoPow(b,s(z),k,mul(t,b),x,bp,'hyp',stepPower(b,z,t)))
lemma('log_upper',[b,n,z,k,x],[lt(1,b),lt(0,n),L(b,n,z),lt(z,k),P(b,k,x)],lt(n,x),
  revealLog(b,n,z,t,upper))
lemma('log_lower',[b,n,z,k,x],[lt(1,b),lt(0,n),L(b,n,z),le(k,z),P(b,k,x)],le(x,n),
  revealLog(b,n,z,t,trans(x,t,n,monoPow(b,k,z,x,t,bp))))
export const aboveLog=(b,n,z,k,x,h,g,p,q,r)=>apply('log_upper',[b,n,z,k,x],[h,g,p,q,r])
export const belowLog=(b,n,z,k,x,h,g,p,q,r)=>apply('log_lower',[b,n,z,k,x],[h,g,p,q,r])
const order=(z,w)=>notLt(w,z,intro(revealLog(b,n,z,t,conflict(n,t,aboveLog(b,n,w,z,t)))))
const fixed0=via(0,logZero(b,z,logInput(b,n,0,z,'hyp')),
  sym(logZero(b,w,logInput(b,n,0,w,'hyp'))))
lemma('log_unique',[b,n,z,w],[L(b,n,z),L(b,n,w)],eq(z,w),cases(eq(z,w),le(b,1),
  via(0,logSmall(b,n,z),sym(logSmall(b,n,w))),cases(eq(z,w),eq(n,0),fixed0,
    have(lt(1,b),notLe(b,1),have(lt(0,n),pos(n),eqLE(z,w,order(z,w),order(w,z)))))))
export const sameLog=(b,n,z,w,p,q)=>apply('log_unique',[b,n,z,w],[p,q])

const xp=powPos(b,z,x,bp)
const gapAbove=convert(s(x),mul(x,b),s(mul(1,x)),mul(b,x),
  timesLt(1,b,x,x,'hyp',xp,refl(x)))
lemma('log_of_power',[b,z,x],[lt(1,b),P(b,z,x)],L(b,x,z),
  getLog(b,x,z,x,'hyp',xp,'hyp',refl(x),gapAbove))
export const logPower=(b,z,x,h,p)=>apply('log_of_power',[b,z,x],[h,p])

// At a successor the answer changes precisely at a power of b.
const nn=s(s(n)),next=mul(t,b)
const stay=witness(z,getLog(b,nn,z,t,'hyp',posSucc(s(n)),'hyp',
  trans(t,s(n),nn,'hyp',use('le_succ',s(n)))))
const step=witness(s(z),logInput(b,next,nn,s(z),eqLE(next,nn,notLt(nn,next),'hyp'),
  logPower(b,s(z),next,'hyp',stepPower(b,z,t))))
const existsAt=n=>ex(w,L(b,n,w))
const advance=obtain(z,L(b,s(n),z),'hyp',revealLog(b,s(n),z,t,
  cases(existsAt(nn),lt(nn,next),stay,step),'hyp',posSucc(n)))
lemma('log_positive_total',[b],[lt(1,b)],all(n,existsAt(s(n))),
  induct(n,witness(0,apply('log_below_base',[b,1])),advance))
const general=obtain(u,eq(n,s(u)),prev(n),change(t=>existsAt(t),s(u),n,sym(),
  spec(p,existsAt(s(p)),u,apply('log_positive_total',[b],[notLe(b,1)]))))
lemma('log_total',[b,n],[],existsAt(n),cases(existsAt(n),le(b,1),
  witness(0,apply('log_small_base',[b,n])),cases(existsAt(n),eq(n,0),
    witness(0,logInput(b,0,n,0,sym(),use('log_at_zero',b))),general)))
export const readLog=(b,n,z,d)=>obtain(z,L(b,n,z),use('log_total',b,n),d)
lemma('nat_log2_two',[z],[L(2,2,z)],eq(z,1),
  sameLog(2,2,z,1,'hyp',logPower(2,1,2,refl(2),onePower(2))))
