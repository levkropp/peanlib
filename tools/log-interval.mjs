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

const [a,b,n,m,k,z,w,x,y,p,t,u]=vars('a base argument m exponent result other value second power tmp u')
const inc=k=>add(k,1)
const logEq=(b,n,k)=>logAt(b,n,t=>eq(t,k))
const xp=powPos(b,k,x,weaken(1,b))
const ceiling=mul(x,b)
const force=notLe(b,1,intro(conflict(n,ceiling,'hyp',trans(ceiling,x,n,
  convert(ceiling,x,ceiling,mul(x,1),times(x,x,b,1,refl(x)))))))
lemma('log_base_of_bounds',[b,n,x],[le(x,n),lt(n,ceiling)],lt(1,b),force)
export const bigBase=(b,n,x,l,h)=>apply('log_base_of_bounds',[b,n,x],[l,h])
const derive=have(lt(1,b),bigBase(b,n,x),getLog(b,n,k,x,'hyp',ltLe(0,x,n,xp)))
lemma('log_from_interval',[b,n,k,x],[P(b,k,x),le(x,n),lt(n,ceiling)],L(b,n,k),derive)
export const ofInterval=(b,n,k,x,p,l,h)=>apply('log_from_interval',[b,n,k,x],[p,l,h])
const lower=powAt(b,k,t=>le(t,n))
const upper=powAt(b,inc(k),t=>lt(n,t))
const assumption=allBounds(b,n,k,x)
function allBounds(b,n,k,x){
  const next=setPower(b,s(k),inc(k),mul(x,b),'ring',stepPower(b,k,x))
  return ofInterval(b,n,k,x,'hyp',atPower(b,k,t=>le(t,n),x),
    atPower(b,inc(k),t=>lt(n,t),mul(x,b),next))
}
const suffices=gen(z,intro(readPower(b,k,x,sameLog(b,n,z,k,'hyp',assumption))))
lemma('nat_log_eq_of_pow_le_of_lt_pow',[b,k,n],[lower,upper],logEq(b,n,k),suffices)

const req=either(neg(eq(k,0)),and(lt(1,b),neg(eq(n,0))))
const equal=atLog(b,n,t=>eq(t,k),z)
const recover=d=>mp(neg(neg(eq(k,0))),'hyp',intro(mp(eq(k,0),'hyp',via(z,sym(equal),d))))
const mustBeBig=notLe(b,1,intro(conflict(1,b,left(neg(eq(n,0)),recover(logSmall(b,n,z))))))
const mustBePos=pos(n,intro(mp(eq(n,0),right(lt(1,b),recover(onZero(b,n,z,'hyp'))))))
const logK=logValue(b,n,z,k,equal)
const necessary=readLog(b,n,z,have(L(b,n,k),logK,
  both(gen(x,intro(powLEAt(b,n,k,k,x,mustBePos,'hyp',refl(k)))),
    gen(x,intro(ltPowAt(b,n,k,inc(k),x,mustBeBig,'hyp',fromEq(s(k),inc(k))))))))
const backward=apply('nat_log_eq_of_pow_le_of_lt_pow',[b,k,n],[left(upper),right(lower,'hyp')])
lemma('nat_log_eq_iff',[b,k,n],[req],iff(logEq(b,n,k),and(lower,upper)),
  both(intro(necessary),intro(backward)))

const atOne=logValue(b,n,z,1,atLog(b,n,t=>eq(t,1),z))
const bigger=notLe(b,1,intro(mp(eq(1,0),['nz',0],logSmall(b,n,1))))
const nonzero=pos(n,intro(mp(eq(1,0),['nz',0],onZero(b,n,1,'hyp'))))
const bounds=readLog(b,n,z,have(L(b,n,1),atOne,both(
  powLEAt(b,n,1,1,b,nonzero,'hyp',refl(1),onePower(b)),
  ltPowAt(b,n,1,2,mul(b,b),bigger,'hyp',refl(2),use('power_at_two',b)))))
const leBn=le(b,n),ltNbb=lt(n,mul(b,b))
const twice=gen(z,intro(sameLog(b,n,z,1,'hyp',
  ofInterval(b,n,1,b,onePower(b),left(ltNbb),right(leBn,'hyp')))))
lemma('nat_log_eq_one_iff_prime',[b,n],[],iff(logEq(b,n,1),and(leBn,ltNbb)),
  both(intro(bounds),intro(twice)))
const seen=use('nat_log_eq_one_iff_prime',b,n)
lemma('nat_log_eq_one_iff',[b,n],[],iff(logEq(b,n,1),conj(ltNbb,lt(1,b),leBn)),
  both(intro(unpack([leBn,ltNbb],forward(logEq(b,n,1),and(leBn,ltNbb),seen),
    pack('hyp',bigBase(b,n,b),'hyp'))),intro(unpack([ltNbb,lt(1,b),leBn],'hyp',
    reverse(logEq(b,n,1),and(leBn,ltNbb),seen,both('hyp','hyp'))))))

const target=mul(n,b),next=mul(x,b)
const mulUp=timesLt(n,next,b,b,'hyp',weaken(1,b),refl(b))
const law=revealLog(b,n,z,x,ofInterval(b,target,s(z),next,stepPower(b,z,x),
  times(x,n,b,b,'hyp',refl(b)),mulUp))
lemma('log_mul_step',[b,n,z],[lt(1,b),lt(0,n),L(b,n,z)],L(b,target,s(z)),law)
export const logMul=(b,n,z,h,g,p)=>apply('log_mul_step',[b,n,z],[h,g,p])
lemma('nat_log_mul_base',[b,n],[lt(1,b),neg(eq(n,0))],
  every([w,z],impl(L(b,target,w),L(b,n,z),eq(w,inc(z)))),
  gens([w,z],intros(2,via(s(z),sameLog(b,target,w,s(z),'hyp',logMul(b,n,z,'hyp',pos(n))),'ring'))))
