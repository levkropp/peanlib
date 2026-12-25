
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,all,every,gen,intro,mp,apply,use,have,via,sym,rw,lemma,entries,invoke,obtain,cases,congr,induct} from '../../tools/calculus.mjs'
import {refl,zero,fromEq,trans,times,timesLt,weaken,leLt,ltLe,notLt,posPred,eqLE,conflict,notLe,change,plus,convert,prev,posSucc,posMul,plusLt,strict} from '../../tools/order.mjs'
import {power as P,choose as C,descFactorial as D,centralBinom as B,fib as F,sub} from '../../tools/graphs.mjs'
import {peelPower,setPower,zeroPower,powerValue,onePower} from '../../tools/power.mjs'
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
import {left,gap,witness,absurd} from '../../tools/calculus.mjs'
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
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M} from '../../tools/graphs.mjs'
import {primeNu,primeSplit,bound,nonunitDvd,nonunit} from '../../tools/prime.mjs'
import {forward,reverse,byEq} from '../../tools/divisibility.mjs'
const [primeP,baseX,exN,valX,valY]=vars('primeP baseX exN valX valY')
const propertyN=n=>all(x,impl(P(baseX,n,x),dvd(primeP,x),dvd(primeP,baseX)))
const primeDvdBase=absurd(mp(dvd(primeP,1),apply('nat_prime_not_dvd_one',[primeP]),change(t=>dvd(primeP,t),x,1,zeroPower(baseX,x),'hyp')))
const byIH=invoke([pp],[P(baseX,exN,pp),dvd(primeP,pp)],dvd(primeP,baseX),[u])
const bySplit=mp(neg(dvd(primeP,u)),forward(dvd(primeP,mul(u,baseX)),either(dvd(primeP,u),dvd(primeP,baseX)),apply('nat_prime_dvd_mul',[primeP,u,baseX]),change(t=>dvd(primeP,t),x,mul(u,baseX),'hyp','hyp')))
lemma('scope_prime_dvd_pow_core',[primeP,baseX],[Pr(primeP)],all(exN,propertyN(exN)),induct(exN,gen(x,intro(intro(primeDvdBase))),gen(x,intro(intro(peelPower(baseX,exN,x,u,cases(dvd(primeP,baseX),dvd(primeP,u),byIH,bySplit)))))))
const primePowerView=(p,b,n)=>all(x,imp(P(b,n,x),dvd(p,x)))
lemma('scope_prime_dvd_of_dvd_pow',[primeP,baseX,exN],[Pr(primeP),primePowerView(primeP,baseX,exN)],dvd(primeP,baseX),readPower(baseX,exN,x,invoke([kk,pp],[P(baseX,kk,pp),dvd(primeP,pp)],dvd(primeP,baseX),[exN,x],['hyp',invoke([pp],[P(baseX,exN,pp)],dvd(primeP,pp),[x])],apply('scope_prime_dvd_pow_core',[primeP,baseX]))))
// The proof is specialized one exponent at a time, then at the graph value.
const primePowResult=(p,b,n,x)=>invoke([kk,pp],[P(b,kk,pp),dvd(p,pp)],dvd(p,b),[n,x],['hyp','hyp'],apply('scope_prime_dvd_pow_core',[p,b]))
lemma('scope_prime_eq_prime_of_dvd_pow',[m,a,b],[Pr(a),Pr(b),primePowerView(a,b,m)],eq(a,b),forward(dvd(a,b),eq(a,b),apply('nat_prime_dvd_prime_iff_eq',[a,b]),apply('scope_prime_dvd_of_dvd_pow',[a,b,m])))
const modPower=n=>every([x,y],impl(P(a,n,x),P(b,n,y),M(m,x,y)))
const modZero=change(t=>M(m,t,y),1,x,sym(zeroPower(a,x)),change(t=>M(m,1,t),1,y,sym(zeroPower(b,y)),use('nat_mod_eq_refl',m,1)))
const modIH=invoke([pp,qq],[P(a,n,pp),P(b,n,qq)],M(m,pp,qq),[u,w])
const modStep=change(t=>M(m,t,y),mul(u,a),x,sym(),change(t=>M(m,mul(u,a),t),mul(w,b),y,sym(),apply('nat_mod_eq_mul',[m,u,w,a,b],[modIH,'hyp'])))
lemma('scope_mod_eq_pow',[m,a,b],[M(m,a,b)],all(n,modPower(n)),induct(n,gen(x,gen(y,intro(intro(modZero)))),gen(x,gen(y,intro(intro(peelPower(a,n,x,u,peelPower(b,n,y,w,modStep))))))))
const baseIsOne=change(t=>Pr(t),x,1,zeroPower(a,x),'hyp')
const nPositive=pos(n)
const powerPrimeFalse=mp(Pr(1),use('nat_not_prime_one'),baseIsOne)
const aZero=mp(Pr(0),use('nat_not_prime_zero'),change(t=>Pr(t),x,0,apply('power_zero_base',[k,x],[change(z=>P(z,s(k),x),a,0,'hyp',setPower(a,n,s(k),x,'hyp'))]),'hyp'))
const aOne=mp(Pr(1),use('nat_not_prime_one'),change(t=>Pr(t),x,1,samePower(a,n,x,1,'hyp',change(z=>P(z,n,1),1,a,sym(),use('power_one_base',n))),'hyp'))
const baseGtOne=strict(1,a,pos(a),intro(mp(eq(a,1),'hyp',sym())))
const baseDivides=apply('power_dvd_of_le',[a,1,n,a,x],[nPositive,onePower(a),'hyp'])
const baseEqual=nonunitDvd(x,a,'hyp',baseDivides,nonunit(a,baseGtOne))
const contradictionPow=conflict(a,x,apply('power_strict_exponent',[a,1,n,a,x],[baseGtOne,'hyp',onePower(a),'hyp']),fromEq(x,a,sym(baseEqual)))
const aLarge=notLt(1,n,intro(contradictionPow))
const primeExponentOne=eqLE(n,1,aLarge,nPositive)
lemma('scope_prime_power_exponent_one_core',[a,n,x],[P(a,n,x),Pr(x)],eq(n,1),cases(eq(n,1),eq(n,0),absurd(mp(Pr(1),use('nat_not_prime_one'),change(t=>Pr(t),x,1,zeroPower(a,x,setPower(a,n,0,x,'hyp')),'hyp'))),cases(eq(n,1),eq(a,0),absurd(obtain(k,eq(n,s(k)),posPred(n,nPositive),aZero)),cases(eq(n,1),eq(a,1),absurd(aOne),primeExponentOne))))
const powerPrimeView=(a,n)=>all(x,imp(P(a,n,x),Pr(x)))
const forceExponent=(a,n)=>readPower(a,n,x,apply('scope_prime_power_exponent_one_core',[a,n,x],['hyp',invoke([pp],[P(a,n,pp)],Pr(pp),[x])]))
lemma('scope_prime_eq_one_of_pow',[a,n],[powerPrimeView(a,n)],eq(n,1),forceExponent(a,n))
lemma('scope_prime_not_prime_pow_prime',[a,n],[neg(eq(n,1))],neg(powerPrimeView(a,n)),intro(mp(eq(n,1),'hyp',apply('scope_prime_eq_one_of_pow',[a,n]))))
lemma('scope_prime_not_prime_pow',[a,n],[le(2,n)],neg(powerPrimeView(a,n)),apply('scope_prime_not_prime_pow_prime',[a,n],[intro(mp(le(2,1),use('lt_irrefl',1),change(t=>le(2,t),n,1,'hyp','hyp')))]))
import {and,both,pack,unpack,gens,intros} from '../../tools/calculus.mjs'
import {coprime as Cp} from '../../tools/graphs.mjs'
import {commonOne} from '../../tools/euclid.mjs'
import {addRightCan} from '../../tools/divisibility.mjs'
const eqView=(a,n,b,m)=>every([x,y],impl(P(a,n,x),P(b,m,y),eq(x,y)))
const exactPrimePow=(a,n,p)=>all(x,imp(P(a,n,x),eq(x,p)))
const fromPower=readPower(a,n,x,have(eq(x,p),invoke([pp],[P(a,n,pp)],eq(pp,p),[x]),have(eq(n,1),apply('scope_prime_power_exponent_one_core',[a,n,x],['hyp',change(t=>Pr(t),p,x,sym(),'hyp')]),both(via(x,sym(samePower(a,n,x,a,'hyp',setPower(a,1,n,a,sym(),onePower(a)))),'hyp'),'hyp'))))
lemma('scope_prime_pow_eq_iff',[p,a,n],[Pr(p)],['iff',exactPrimePow(a,n,p),and(eq(a,p),eq(n,1))],both(intro(fromPower),intro(unpack([eq(a,p),eq(n,1)],'hyp',gen(x,intro(via(a,samePower(a,n,x,a,'hyp',setPower(a,1,n,a,sym(),onePower(a))),'hyp')))))))
const equalPower=invoke([pp,qq],[P(a,n,pp),P(b,m,qq)],eq(pp,qq),[x,y])
const divA=apply('power_dvd_of_le',[a,1,n,a,x],[pos(n),onePower(a),'hyp'])
const divB=change(t=>dvd(a,t),x,y,equalPower,divA)
const primeEqual=forward(dvd(a,b),eq(a,b),apply('nat_prime_dvd_prime_iff_eq',[a,b]),primePowResult(a,b,m,y))
const eqPrime=have(dvd(a,y),divB,primeEqual)
const expEqual=apply('scope_power_inj_exponent',[a,n,m,x,y],[bound(a),'hyp',change(t=>P(t,m,y),b,a,sym(),'hyp'),equalPower])
lemma('scope_prime_pow_inj_prime',[a,b,n,m],[Pr(a),Pr(b),neg(eq(n,0)),neg(eq(m,0)),eqView(a,n,b,m)],and(eq(a,b),eq(n,m)),readPower(a,n,x,readPower(b,m,y,have(eq(a,b),eqPrime,both('hyp',expEqual)))))
const succEq=(a,b,n,m)=>eqView(a,add(n,1),b,add(m,1))
const succNz=n=>intro(mp(eq(0,s(n)),['nz',n],via(add(n,1),sym(),'ring')))
const plusNz=n=>intro(mp(eq(s(n),0),['nz',n],via(add(n,1),'ring','hyp')))
lemma('scope_prime_pow_inj',[a,b,n,m],[Pr(a),Pr(b),succEq(a,b,n,m)],and(eq(a,b),eq(n,m)),unpack([eq(a,b),eq(add(n,1),add(m,1))],apply('scope_prime_pow_inj_prime',[a,b,add(n,1),add(m,1)],['hyp','hyp',plusNz(n),plusNz(m),'hyp']),both('hyp',addRightCan(n,m,1))))
const coprimePowLeft=(a,b,n)=>all(x,imp(P(a,n,x),Cp(x,b)))
const coprimePowRight=(a,b,n)=>all(x,imp(P(b,n,x),Cp(a,x)))
const fromCp=gen(x,intro(apply('coprime_of_no_common_prime',[x,b],[gen(primeP,intro(intro(intro(mp(eq(primeP,1),primeNu(primeP),commonOne(a,b,primeP,primePowResult(primeP,a,n,x),'hyp','hyp'))))))])))
const toCp=readPower(a,n,x,apply('nat_coprime_of_dvd_left',[a,x,b],[apply('power_dvd_of_le',[a,1,n,a,x],['hyp',onePower(a),'hyp']),invoke([pp],[P(a,n,pp)],Cp(pp,b),[x])]))
lemma('scope_coprime_pow_left_iff',[n,a,b],[lt(0,n)],['iff',coprimePowLeft(a,b,n),Cp(a,b)],both(intro(toCp),intro(fromCp)))
const fromRight=gen(x,intro(apply('coprime_of_no_common_prime',[a,x],[gen(primeP,intro(intro(intro(mp(eq(primeP,1),primeNu(primeP),commonOne(a,b,primeP,'hyp',primePowResult(primeP,b,n,x),'hyp'))))))])))
const toRight=readPower(b,n,x,apply('nat_coprime_of_dvd_right',[a,b,x],[apply('power_dvd_of_le',[b,1,n,b,x],['hyp',onePower(b),'hyp']),invoke([pp],[P(b,n,pp)],Cp(a,pp),[x])]))
lemma('scope_coprime_pow_right_iff',[n,a,b],[lt(0,n)],['iff',coprimePowRight(a,b,n),Cp(a,b)],both(intro(toRight),intro(fromRight)))
const primeCpRight=gen(x,intro(apply('coprime_of_no_common_prime',[a,x],[gen(primeP,intro(intro(intro(mp(dvd(p,a),'hyp',change(t=>dvd(t,a),primeP,p,forward(dvd(primeP,p),eq(primeP,p),apply('nat_prime_dvd_prime_iff_eq',[primeP,p]),primePowResult(primeP,p,m,x)),'hyp'))))))])))
lemma('scope_prime_coprime_pow_of_not_dvd',[p,m,a],[Pr(p),neg(dvd(p,a))],coprimePowRight(a,p,m),primeCpRight)
lemma('scope_mod_eq_pow_view',[m,a,b,n],[M(m,a,b)],modPower(n),invoke([kk],[],modPower(kk),[n],[],apply('scope_mod_eq_pow',[m,a,b])))
lemma('scope_prime_not_prime_pow_flat',[a,n],[le(2,n),powerPrimeView(a,n)],'bot',mp(powerPrimeView(a,n),apply('scope_prime_not_prime_pow',[a,n])))
const coprimePrimePair=gen(x,gen(y,intro(intro(apply('coprime_of_no_common_prime',[x,y],[gen(primeP,intro(intro(intro(mp(eq(a,b),'hyp',via(primeP,sym(forward(dvd(primeP,a),eq(primeP,a),apply('nat_prime_dvd_prime_iff_eq',[primeP,a]),primePowResult(primeP,a,n,x))),forward(dvd(primeP,b),eq(primeP,b),apply('nat_prime_dvd_prime_iff_eq',[primeP,b]),primePowResult(primeP,b,m,y))))))))])))))
lemma('scope_coprime_pow_primes',[a,b,n,m],[Pr(a),Pr(b),neg(eq(a,b))],every([x,y],impl(P(a,n,x),P(b,m,y),Cp(x,y))),coprimePrimePair)
import {msym} from '../../tools/modular.mjs'
import {subZero} from '../../tools/truncated.mjs'
import {factor} from '../../tools/divisibility.mjs'
const [diffBase,diffPow,baseA,baseB,targetA,targetB,quotK,rr]=vars('diffBase diffPow baseA baseB targetA targetB quotK rr')
const congrBase=invoke([pp],[sub(a,b,pp)],M(pp,a,b),[diffBase],['hyp'],apply('nat_mod_eq_difference',[a,b]))
const congrPow=invoke([kk,pp,qq],[P(a,kk,pp),P(b,kk,qq)],M(diffBase,pp,qq),[n,x,y],['hyp','hyp'],apply('scope_mod_eq_pow',[diffBase,a,b],[congrBase]))
const cutPow=invoke([pp],[sub(x,y,pp)],dvd(diffBase,pp),[diffPow],['hyp'],apply('nat_mod_eq_dvd_prime',[diffBase,y,x],[msym(diffBase,x,y,congrPow)]))
const monoAB=invoke([kk,pp,qq],[P(a,kk,pp),P(b,kk,qq)],le(pp,qq),[n,x,y],['hyp','hyp'],apply('power_mono_base',[a,b],[weaken(a,b,notLe(b,a))]))
const zeroCut=change(t=>dvd(diffBase,t),0,diffPow,sym(subZero(x,y,diffPow,monoAB)),use('divides_zero',diffBase))
lemma('scope_sub_dvd_pow_sub_pow',[a,b,n,diffBase,x,y,diffPow],[sub(a,b,diffBase),P(a,n,x),P(b,n,y),sub(x,y,diffPow)],dvd(diffBase,diffPow),cases(dvd(diffBase,diffPow),le(b,a),cutPow,zeroCut))
lemma('scope_sub_one_dvd_pow_sub_one',[a,n,diffBase,x,diffPow],[sub(a,1,diffBase),P(a,n,x),sub(x,1,diffPow)],dvd(diffBase,diffPow),apply('scope_sub_dvd_pow_sub_pow',[a,1,n,diffBase,x,1,diffPow],['hyp','hyp',use('power_one_base',n),'hyp']))
const powerOfPower=(a,m,k,x,u,q)=>{
 const [i,v,z]=vars('iter exponent intermediate')
 const lifted=invoke([i,v],[P(x,i,v)],P(a,mul(m,i),v),[q,z],['hyp'],apply('power_mul_exponents',[a,m,x]))
 const aligned=setPower(a,mul(m,q),k,z,'hyp',lifted)
 return readPower(x,q,z,change(t=>P(x,q,t),z,u,samePower(a,k,z,u,aligned),'hyp'))
}
lemma('scope_pow_sub_pow_dvd_pow_sub_pow',[m,k,a,b],[dvd(m,k)],every([x,y,diffBase,u,w,diffPow],impl(P(a,m,x),P(b,m,y),sub(x,y,diffBase),P(a,k,u),P(b,k,w),sub(u,w,diffPow),dvd(diffBase,diffPow))),gens([x,y,diffBase,u,w,diffPow],intros(6,factor(m,k,quotK,apply('scope_sub_dvd_pow_sub_pow',[x,y,quotK,diffBase,u,w,diffPow],['hyp',powerOfPower(a,m,k,x,u,quotK),powerOfPower(b,m,k,y,w,quotK),'hyp'])))))
lemma('scope_pow_sub_one_dvd_pow_sub_one',[m,k,a],[dvd(m,k)],every([x,diffBase,u,diffPow],impl(P(a,m,x),sub(x,1,diffBase),P(a,k,u),sub(u,1,diffPow),dvd(diffBase,diffPow))),gens([x,diffBase,u,diffPow],intros(4,invoke([pp,qq,rr,h0,h1,j],[P(a,m,pp),P(1,m,qq),sub(pp,qq,rr),P(a,k,h0),P(1,k,h1),sub(h0,h1,j)],dvd(rr,j),[x,1,diffBase,u,1,diffPow],['hyp',use('power_one_base',m),'hyp','hyp',use('power_one_base',k),'hyp'],apply('scope_pow_sub_pow_dvd_pow_sub_pow',[m,k,a,1])))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_')).map(([id,r])=>[id,r.formula,r.script])







