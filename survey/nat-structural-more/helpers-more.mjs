
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,all,every,gen,intro,mp,apply,use,have,via,sym,rw,lemma,entries,invoke,obtain,cases,congr,induct} from '../../tools/calculus.mjs'
import {refl,zero,fromEq,trans,times,timesLt,weaken,leLt,ltLe,notLt,posPred,eqLE,conflict,notLe,change,plus,convert,prev,posSucc,posMul,plusLt} from '../../tools/order.mjs'
import {power as P,choose as C,descFactorial as D,centralBinom as B,fib as F,sub} from '../../tools/graphs.mjs'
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

import {raise} from '../../tools/choose-step.mjs'
import {choosePos} from '../../tools/choose.mjs'
import {sameFib,setFib} from '../../tools/fibonacci.mjs'
import {plusOne} from '../../tools/fib-order.mjs'
import {left,gap,witness} from '../../tools/calculus.mjs'
import {exactSub} from '../../tools/multichoose.mjs'
const [j,r0,c0,c1,g0,g1,h0,h1]=vars('step otherGap oldChoose nextChoose oldFib newFib squareOld squareNew')
const rowK=add(n,k),baseN=add(n,1),boundK=k=>every([x,p],impl(C(add(n,k),k,x),P(baseN,k,p),le(x,p)))
const pairRaise=raise(rowK,k,u,x,'hyp',chooseRow(add(n,s(k)),s(rowK),s(k),x,'ring'))
const productLE=convert(s(rowK),mul(baseN,s(k)),s(rowK),add(s(rowK),mul(n,k)),witness(mul(n,k)))
const compareProduct=convert(mul(x,s(k)),mul(mul(baseN,u),s(k)),mul(s(rowK),u),mul(mul(baseN,s(k)),u),times(s(rowK),mul(baseN,s(k)),u,u,productLE,refl(u)),sym(pairRaise))
const cancelFactor=notLt(mul(baseN,u),x,intro(conflict(mul(mul(baseN,u),s(k)),mul(x,s(k)),timesLt(mul(baseN,u),x,s(k),s(k),'hyp',posSucc(k),refl(s(k))),compareProduct)))
lemma('scope_choose_add_le_add_one_pow_core',[n],[],all(k,boundK(k)),induct(k,
 gen(x,gen(p,intro(intro(rw(x,1,firstChoose(add(n,0),x),fromEq(1,p,sym(zeroPower(baseN,p)))))))),
 gen(x,gen(p,intro(intro(peelPower(baseN,k,p,q,readChoose(rowK,k,u,trans(x,mul(baseN,u),p,cancelFactor,convert(mul(baseN,u),p,mul(u,baseN),mul(q,baseN),times(u,q,baseN,baseN,invoke([pp,qq],[C(rowK,k,pp),P(baseN,k,qq)],le(pp,qq),[u,q]),refl(baseN)),'ring',sym()))))))))))
lemma('scope_choose_add_le_add_one_pow',[n,k,x,p],[C(add(n,k),k,x),P(baseN,k,p)],le(x,p),invoke([pp,qq],[C(add(n,k),k,pp),P(baseN,k,qq)],le(pp,qq),[x,p],['hyp','hyp'],use('scope_choose_add_le_add_one_pow_core',n,k)))
const subBound=gap(r0,k,n,apply('scope_choose_add_le_add_one_pow',[r0,k,x,p],[chooseRow(n,add(r0,k),k,x,via(add(k,r0),sym(),'ring')),change(t=>P(t,k,p),r,add(r0,1),apply('sub_unique',[add(n,1),k,r,add(r0,1)],['hyp',exactSub(add(n,1),k,add(r0,1),rw(n,add(k,r0),sym()))]),'hyp')]),notLt(n,k))
lemma('scope_choose_le_sub_pow',[n,k,x,r,p],[C(n,k,x),sub(add(n,1),k,r),P(r,k,p)],le(x,p),cases(le(x,p),lt(n,k),rw(x,0,outside(n,k,x),zero(p)),subBound))
const twiceA=mul(2,a),twiceB=mul(2,b),rowA=s(twiceA)
const strictRow=apply('choose_row_strict',[twiceA,a,x,u],[pos(a),convert(a,s(twiceA),a,add(a,s(a)),witness(s(a))),'hyp','hyp'])
const rowLE=convert(rowA,twiceB,mul(s(a),2),mul(b,2),times(s(a),b,2,2,'hyp',refl(2)),'ring')
// s(2*a) <= 2*s(a) <= 2*b.
const rowLE2=trans(rowA,mul(2,s(a)),twiceB,convert(rowA,mul(2,s(a)),rowA,add(rowA,1),witness(1)),times(2,2,s(a),b,refl(2),'hyp'))
const rowMono=invoke([pp,qq],[C(rowA,a,pp),C(twiceB,a,qq)],le(pp,qq),[u,w],['hyp','hyp'],apply('nat_choose_le_choose',[rowA,twiceB,a],[rowLE2]))
const middle=apply('nat_choose_le_central_binom',[a,b,w,y])
const zeroCentral=rw(x,1,apply('nat_central_binom_zero',[x],[change(t=>B(t,x),a,0,'hyp','hyp')]),invoke([pp],[B(b,pp)],le(2,pp),[y],['hyp'],apply('nat_two_le_central_binom',[b],[change(t=>lt(t,b),a,0,'hyp','hyp')])))
lemma('scope_central_binom_strict',[a,b],[lt(a,b)],every([x,y],impl(B(a,x),B(b,y),lt(x,y))),gen(x,gen(y,intro(intro(cases(lt(x,y),eq(a,0),zeroCentral,readChoose(rowA,a,u,readChoose(twiceB,a,w,ltLe(x,u,y,strictRow,trans(u,w,y,rowMono,middle))))))))))
const fibSquare=apply('fib_double_pair',[n,g0,g1],['hyp',plusOne(n,g1)])
const fibTwice=left(F(s(s(mul(2,n))),add(mul(g0,g1),mul(g1,add(g0,g1)))),fibSquare)
const square0=samePower(g0,2,h0,mul(g0,g0),'hyp',use('power_at_two',g0)),square1=samePower(g1,2,h1,mul(g1,g1),'hyp',use('power_at_two',g1))
lemma('scope_fib_two_mul_add_one',[n,x,g1,h1,g0,h0],[F(add(mul(2,n),1),x),F(add(n,1),g1),P(g1,2,h1),F(n,g0),P(g0,2,h0)],eq(x,add(h1,h0)),via(add(mul(g0,g0),mul(g1,g1)),sameFib(s(mul(2,n)),x,add(mul(g0,g0),mul(g1,g1)),setFib(add(mul(2,n),1),s(mul(2,n)),x,'ring'),fibTwice),rw(h0,mul(g0,g0),square0,rw(h1,mul(g1,g1),square1))))
lemma('scope_fermat_strict_mono',[a,b],[lt(a,b)],every([u,x,w,y],impl(P(2,a,u),P(2,u,x),P(2,b,w),P(2,w,y),lt(add(x,1),add(y,1)))),gen(u,gen(x,gen(w,gen(y,intro(intro(intro(intro(plusLt(x,y,1,1,apply('power_strict_exponent',[2,u,w,x,y],[refl(2),apply('power_strict_exponent',[2,a,b,u,w],[refl(2)])]),refl(1)))))))))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_')).map(([id,r])=>[id,r.formula,r.script])







