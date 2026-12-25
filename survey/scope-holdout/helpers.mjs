
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,all,every,gen,intro,mp,apply,use,have,via,sym,rw,lemma,entries,invoke,obtain,cases,congr,induct} from '../../tools/calculus.mjs'
import {refl,zero,fromEq,trans,times,timesLt,weaken,leLt,ltLe,notLt,posPred,eqLE,conflict,notLe,change,plus,convert,prev,posSucc,posMul} from '../../tools/order.mjs'
import {power as P,choose as C,descFactorial as D,centralBinom as B} from '../../tools/graphs.mjs'
import {peelPower,setPower,zeroPower,powerValue} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {readDesc} from '../../tools/ordered-selections.mjs'
import {highD} from '../../tools/factorial-powers.mjs'
import {outside,firstChoose,chooseCol,chooseRow} from '../../tools/choose.mjs'
import {readChoose,stepChoose} from '../../tools/pascal.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
const [a,b,n,m,k,x,y,z,u,w,p,q,kk,pp,qq]=vars('a b exponent m pred value other z u w p q innerExp innerP innerQ')
const baseMono=(n,u,w)=>invoke([kk,pp,qq],[P(a,kk,pp),P(b,kk,qq)],le(pp,qq),[n,u,w],['hyp','hyp'],apply('power_mono_base',[a,b],[weaken(a,b,'hyp')]))
const strictMul=rw(mul(w,a),mul(a,w),'ring',rw(mul(w,b),mul(b,w),'ring',
  timesLt(a,b,w,w,'hyp',powPos(b,k,w,leLt(0,a,b,zero(a),'hyp')),refl(w))))
const step=rw(x,mul(u,a),'hyp',rw(y,mul(w,b),'hyp',
  leLt(mul(u,a),mul(w,a),mul(w,b),times(u,w,a,a,baseMono(k,u,w),refl(a)),strictMul)))
lemma('scope_power_strict_base',[a,b,n,x,y],[lt(a,b),neg(eq(n,0)),P(a,n,x),P(b,n,y)],lt(x,y),
  obtain(k,eq(n,s(k)),posPred(n,pos(n)),
    peelPower(a,k,x,u,peelPower(b,k,y,w,step,setPower(b,n,s(k),y,'hyp')),setPower(a,n,s(k),x,'hyp'))))
const strictBase=(a,b,n,x,y)=>apply('scope_power_strict_base',[a,b,n,x,y])
const contradiction=(x,y,d,e)=>conflict(x,y,d,fromEq(y,x,e))
lemma('scope_power_inj_base',[a,b,n,x,y],[neg(eq(n,0)),P(a,n,x),P(b,n,y),eq(x,y)],eq(a,b),
  eqLE(a,b,notLt(b,a,intro(contradiction(y,x,strictBase(b,a,n,y,x),"hyp"))),notLt(a,b,intro(contradiction(x,y,strictBase(a,b,n,x,y),sym())))))
const strictExp=(a,n,m,x,y)=>apply('power_strict_exponent',[a,n,m,x,y])
lemma('scope_power_inj_exponent',[a,n,m,x,y],[lt(1,a),P(a,n,x),P(a,m,y),eq(x,y)],eq(n,m),
  eqLE(n,m,notLt(m,n,intro(contradiction(y,x,strictExp(a,m,n,y,x),"hyp"))),notLt(n,m,intro(contradiction(x,y,strictExp(a,n,m,x,y),sym())))))
lemma('scope_choose_le_pow',[n,k,x,p],[C(n,k,x),P(n,k,p)],le(x,p),
  readDesc(n,k,z,trans(x,z,p,apply('nat_choose_le_desc_factorial',[n,k,x,z]),highD(n,k,z,p))))
const strictD=invoke([u,w],[C(n,k,u),D(n,k,w)],lt(u,w),[x,z],['hyp','hyp'],apply('nat_choose_lt_desc_factorial',[n,k]))
const edge=change(t=>lt(t,p),0,x,sym(outside(n,k,x,notLe(k,n))),powPos(n,k,p,pos(n)))
lemma('scope_choose_lt_pow',[n,k,x,p],[neg(eq(n,0)),le(2,k),C(n,k,x),P(n,k,p)],lt(x,p),
  cases(lt(x,p),le(k,n),readDesc(n,k,z,ltLe(x,z,p,strictD,highD(n,k,z,p))),edge))

const [r,t]=vars('requestedPower otherRequested')
const eqBase=every([r,t],impl(P(a,n,r),P(b,n,t),eq(r,t)))
const eqExp=every([r,t],impl(P(a,n,r),P(a,m,t),eq(r,t)))
lemma('scope_power_inj_base_view',[n,a,b],[neg(eq(n,0)),eqBase],eq(a,b),
  readPower(a,n,x,readPower(b,n,y,apply('scope_power_inj_base',[a,b,n,x,y],['hyp','hyp','hyp',invoke([r,t],[P(a,n,r),P(b,n,t)],eq(r,t),[x,y])]))))
lemma('scope_power_inj_exponent_view',[a,n,m],[le(2,a),eqExp],eq(n,m),
  readPower(a,n,x,readPower(a,m,y,apply('scope_power_inj_exponent',[a,n,m,x,y],['hyp','hyp','hyp',invoke([r,t],[P(a,n,r),P(a,m,t)],eq(r,t),[x,y])]))))
const baseMonoSelf=invoke([kk,pp,qq],[P(a,kk,pp),P(b,kk,qq)],le(pp,qq),[a,x,z],['hyp','hyp'],apply('power_mono_base',[a,b]))
const sameArg=eqLE(a,b,'hyp',change(v=>le(v,a),0,b,sym(),zero(a)))
const equalPow=fromEq(z,y,samePower(b,b,z,y,setPower(b,a,b,z,sameArg),'hyp'))
const incPow=apply('power_mono_exponent',[b,a,b,z,y],[pos(b),'hyp','hyp','hyp'])
lemma('scope_pow_self_mono',[a,b],[le(a,b)],every([x,y],impl(P(a,a,x),P(b,b,y),le(x,y))),
  gen(x,gen(y,intro(intro(readPower(b,a,z,trans(x,z,y,baseMonoSelf,cases(le(z,y),eq(b,0),equalPow,incPow))))))))


const [i,cp,cv,pv]=vars('predecessor previousPower chooseTmp powerTmp')
const rowBound=n=>every([k,x,p],impl(C(s(n),k,x),P(2,n,p),le(x,p)))
const baseRow=trans(x,1,p,apply('scope_choose_le_pow',[1,k,x,1],['hyp',use('power_one_base',k)]),fromEq(1,p,sym(zeroPower(2,p))))
const ihChoose=(k,z,q)=>invoke([kk,pp,qq],[C(s(n),kk,pp),P(2,n,qq)],le(pp,qq),[k,z,q])
const stepRowZero=rw(x,1,firstChoose(s(s(n)),x,chooseCol(s(s(n)),k,0,x,'hyp')),powPos(2,s(n),p,posSucc(1)))
const pascalValue=stepChoose(s(n),i,x,u,w,chooseCol(s(s(n)),k,s(i),x,'hyp'))
const sumBound=convert(add(u,w),mul(q,2),add(u,w),add(q,q),plus(u,q,w,q,ihChoose(i,u,q),ihChoose(s(i),w,q)),'ring','ring')
const stepRow=peelPower(2,n,p,q,cases(le(x,p),eq(k,0),
  stepRowZero,
  obtain(i,eq(k,s(i)),prev(k),readChoose(s(n),i,u,readChoose(s(n),s(i),w,
    rw(x,add(u,w),pascalValue,rw(p,mul(q,2),'hyp',sumBound)))))))
lemma('scope_choose_succ_le_two_pow_core',[],[],all(n,rowBound(n)),induct(n,gen(k,gen(x,gen(p,intro(intro(baseRow))))),gen(k,gen(x,gen(p,intro(intro(stepRow)))))))
const rowPower=(n,k,x,p,h,d)=>invoke([kk,pp,qq],[C(s(n),kk,pp),P(2,n,qq)],le(pp,qq),[k,x,p],[h,d],use('scope_choose_succ_le_two_pow_core',n))
lemma('scope_choose_succ_le_two_pow_view',[n,k,x,p],[C(add(n,1),k,x),P(2,n,p)],le(x,p),rowPower(n,k,x,p,chooseRow(add(n,1),s(n),k,x,'ring')))
const zeroRowLe=cases(le(x,p),eq(k,0),
  rw(x,1,firstChoose(0,x,chooseCol(0,k,0,x,'hyp',chooseRow(n,0,k,x,'hyp'))),rw(p,1,zeroPower(2,p,setPower(2,n,0,p,'hyp')),refl(1))),
  rw(x,0,outside(0,k,x,pos(k),chooseRow(n,0,k,x,'hyp')),zero(p)))
const positiveExponent=change(t=>lt(i,t),s(i),n,sym(),refl(s(i)))
const earlierRow=rowPower(i,k,x,q,chooseRow(n,s(i),k,x,'hyp'))
const strictPow=apply('power_strict_exponent',[2,i,n,q,p],[refl(2),positiveExponent])
const strictChoose=obtain(i,eq(n,s(i)),posPred(n),readPower(2,i,q,leLt(x,q,p,earlierRow,strictPow)))
lemma('scope_choose_lt_two_pow',[n,k],[lt(0,n)],every([x,p],impl(C(n,k,x),P(2,n,p),lt(x,p))),gen(x,gen(p,intro(intro(strictChoose)))))
const looseChoose=cases(le(x,p),eq(n,0),
  zeroRowLe,
  obtain(i,eq(n,s(i)),posPred(n,pos(n)),readPower(2,i,q,trans(x,q,p,earlierRow,weaken(q,p,strictPow)))))
lemma('scope_choose_le_two_pow',[n,k,x,p],[C(n,k,x),P(2,n,p)],le(x,p),looseChoose)
const powerOfFour=n=>invoke([kk,qq],[P(4,kk,qq)],P(2,mul(2,kk),qq),[n,p],['hyp'],
  apply('power_mul_exponents',[2,2,4],[powerValue(2,2,mul(2,2),4,'ring',use('power_at_two',2))]))
lemma('scope_central_binom_le_four_pow',[n,x,p],[B(n,x),P(4,n,p)],le(x,p),
  apply('scope_choose_le_two_pow',[mul(2,n),n,x,p],['hyp',powerOfFour(n)]))
lemma('scope_central_binom_lt_four_pow',[n],[neg(eq(n,0))],every([x,p],impl(B(n,x),P(4,n,p),lt(x,p))),
  gen(x,gen(p,intro(intro(invoke([pp,qq],[C(mul(2,n),n,pp),P(2,mul(2,n),qq)],lt(pp,qq),[x,p],['hyp',powerOfFour(n)],
    apply('scope_choose_lt_two_pow',[mul(2,n),n],[posMul(2,n,posSucc(1),pos(n))])))))))
lemma('scope_choose_middle_le_four_pow',[n,x,p],[C(add(mul(2,n),1),n,x),P(4,n,p)],le(x,p),
  apply('scope_choose_succ_le_two_pow_view',[mul(2,n),n,x,p],['hyp',powerOfFour(n)]))

export const helpers=[...entries].filter(([id])=>id.startsWith('scope_')).map(([id,r])=>[id,r.formula,r.script])







