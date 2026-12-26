import {helpers as prior} from './choose-val-helpers.mjs'
import {factorization as V,factFac as FF,readFactFac as readFF,readFactor as readV} from '../../survey/nat-factorization-range-product-exact/factorization-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,rw,gap,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,cancel,cancelMulLt,prev} from '../../tools/order.mjs'
import {prime as Pr} from '../../tools/sequence.mjs'
import {reverse,forward,pos,iff} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {choose as C,log as L,quotient as Q,power as P,factorial as F,sub as S} from '../../tools/graphs.mjs'
import {readQ,readSub} from '../../tools/log-division.mjs'
import {readLog} from '../../tools/logarithm.mjs'
import {strongInduction} from '../../tools/prime-divisors.mjs'
const [p,n,k,l,a,b,c,e,f,g,z,ee,ff,gg,zz,x,y,w,u,j,h,t,i]=vars('bcP bcN bcK bcL bcA bcB bcC bcE bcF bcG bcZ bcEE bcFF bcGG bcZZ bcX bcY bcW bcU bcJ bcH bcT bcI')
const carry=(a,b)=>s(add(a,b))
const pred=(n,k,l)=>le(n,carry(k,l))
const sumUpper=convert(s(carry(k,l)),mul(p,s(carry(a,b))),add(s(k),s(l)),add(mul(p,s(a)),mul(p,s(b))),plus(s(k),mul(p,s(a)),s(l),mul(p,s(b)),apply('quotient_upper',[k,p,a],['hyp','hyp']),apply('quotient_upper',[l,p,b],['hyp','hyp'])))
const nUpper=leLt(n,carry(k,l),mul(p,s(carry(a,b))),'hyp',sumUpper)
const prodLower=forward(le(s(carry(a,b)),c),le(mul(p,s(carry(a,b))),n),apply('le_quotient_iff',[n,p,c,s(carry(a,b))],['hyp','hyp']))
lemma('scope_choose_quotient_carry_upper',[p,n,k,l,a,b,c],[lt(0,p),pred(n,k,l),Q(k,p,a),Q(l,p,b),Q(n,p,c)],pred(c,a,b),notLt(carry(a,b),c,intro(conflict(n,mul(p,s(carry(a,b))),nUpper,prodLower))))


const pPos=leLt(0,1,p,zero(1),bound(p))
const sum=(f,g,z)=>add(add(f,g),z)
const prop=n=>{const [k,l,e,f,g,z]=vars('propK propL propE propF propG propZ');return every([k,l,e,f,g,z],impl(pred(n,k,l),FF(n,p,e),FF(k,p,f),FF(l,p,g),L(p,n,z),le(e,sum(f,g,z))))}
const qRec=(n,q,e,f)=>invoke([j,h],[FF(n,p,j),FF(q,p,h)],eq(j,add(h,q)),[e,f],['hyp','hyp'],apply('scope_factorization_factfac_quotient_rec',[p,n,q]))
const qZero=n=>apply('quotient_unique',[n,p,c,0],['hyp',apply('division_quotient',[n,p,0,n],[both('hyp','ring')])])
const eZero=n=>via(add(ee,c),qRec(n,c,e,ee),rw(ee,0,apply('scope_factorization_factfac_zero',[p,ee],[change(t=>FF(t,p,ee),c,0,qZero(n),'hyp')]),rw(c,0,qZero(n))))
const small=n=>change(t=>le(t,sum(f,g,z)),0,e,sym(eZero(n)),zero(sum(f,g,z)))

const qLess=n=>cases(lt(c,n),eq(c,0),change(t=>lt(t,n),0,c,sym(),ltLe(0,p,n,pPos,'hyp')),ltLe(c,mul(p,c),n,convert(s(c),mul(p,c),s(mul(1,c)),mul(p,c),timesLt(1,p,c,c,bound(p),pos(c),refl(c))),apply('quotient_lower',[n,p,c])))
const [k0,l0,e0,f0,g0,z0]=vars('argK argL argE argF argG argZ')
const recGoal=(n,ih)=>invoke([k0,l0,e0,f0,g0,z0],[pred(c,k0,l0),FF(c,p,e0),FF(k0,p,f0),FF(l0,p,g0),L(p,c,z0)],le(e0,sum(f0,g0,z0)),[a,b,ee,ff,gg,zz],[apply('scope_choose_quotient_carry_upper',[p,n,k,l,a,b,c],[pPos,'hyp','hyp','hyp','hyp']),'hyp','hyp','hyp','hyp'],ih(c,qLess(n)))

const addRec=(n,ih)=>plus(ee,sum(ff,gg,zz),c,carry(a,b),recGoal(n,ih),apply('scope_choose_quotient_carry_upper',[p,n,k,l,a,b,c],[pPos,'hyp','hyp','hyp','hyp']))
const logRec=n=>apply('log_division_step',[p,n,c,z,zz],[bound(p),'hyp','hyp','hyp','hyp'])
const regular=(n,ih)=>convert(e,sum(f,g,z),add(ee,c),add(sum(ff,gg,zz),carry(a,b)),addRec(n,ih),qRec(n,c,e,ee),rw(f,add(ff,a),qRec(k,a,f,ff),rw(g,add(gg,b),qRec(l,b,g,gg),rw(z,add(zz,1),logRec(n)))))
const step=(n,ih)=>gens([k,l,e,f,g,z],intros(5,readQ(n,p,c,readFF(c,p,ee,cases(le(e,sum(f,g,z)),lt(n,p),small(n),have(le(p,n),notLt(n,p,'hyp'),readQ(k,p,a,readQ(l,p,b,readFF(a,p,ff,readFF(b,p,gg,readLog(p,c,zz,regular(n,ih))))))))))))
lemma('scope_choose_factfac_carry_log',[p],[Pr(p)],all(n,prop(n)),strongInduction(prop,step))







import {readFact,readPower,samePower} from '../../tools/recursion.mjs'

import {posMul} from '../../tools/order.mjs'
const facPos=(n,x)=>invoke([k0,e0],[F(k0,e0)],lt(0,e0),[n,x],['hyp'],use('nat_factorial_pos'))
const choosePos=apply('choose_positive',[n,k,x])
const productEq=apply('nat_add_choose_mul_factorial_mul_factorial',[l,k,x,u,y,w],[change(t=>C(t,k,x),n,add(l,k),via(add(k,l),sym(),'ring'),'hyp'),'hyp','hyp',change(t=>F(t,w),n,add(l,k),via(add(k,l),sym(),'ring'),'hyp')])
const mulExp=(a,b,z,e,f,nzA,nzB,h='hyp')=>invoke([e0,f0,g0],[V(mul(a,b),p,e0),V(a,p,f0),V(b,p,g0)],eq(e0,add(f0,g0)),[z,e,f],[h,'hyp','hyp'],apply('scope_factorization_mul_nonzero',[p,a,b],[nzA,nzB]))
const firstExp=mulExp(x,u,h,e,g,nonzero(x,choosePos),nonzero(u,facPos(l,u)))
const secondExp=mulExp(mul(x,u),y,j,h,f,nonzero(mul(x,u),posMul(x,u,choosePos,facPos(l,u))),nonzero(y,facPos(k,y)),change(t=>V(t,p,j),w,mul(mul(x,u),y),sym(productEq),'hyp'))
const jEq=via(add(h,f),secondExp,add(add(e,g),f),congr(t,add(t,f),h,add(e,g),firstExp),'ring')
const nPred=change(t=>le(t,carry(k,l)),add(k,l),n,'hyp',use('le_succ',add(k,l)))
const jBound=invoke([k0,l0,e0,f0,g0,z0],[pred(n,k0,l0),FF(n,p,e0),FF(k0,p,f0),FF(l0,p,g0),L(p,n,z0)],le(e0,sum(f0,g0,z0)),[k,l,j,f,g,z],[nPred,witness(w,both('hyp','hyp')),witness(y,both('hyp','hyp')),witness(u,both('hyp','hyp')),'hyp'],invoke([i],[],prop(i),[n],[],apply('scope_choose_factfac_carry_log',[p])))
const eBound=cancel(e,z,add(f,g),convert(add(e,add(f,g)),add(z,add(f,g)),j,sum(f,g,z),jBound,sym(jEq),'ring'))
const inRange=gap(l,k,n,readFact(n,w,readFact(k,y,readFact(l,u,readV(w,p,j,readV(y,p,f,readV(u,p,g,readV(mul(x,u),p,h,eBound))))))))
const vZero=(n,x,e)=>invoke([i],[V(0,p,i)],eq(i,0),[e],[change(t=>V(t,p,e),x,0,invoke([i],[C(n,k,i)],eq(i,0),[x],['hyp'],apply('nat_choose_eq_zero_of_lt',[n,k])),'hyp')],use('scope_factorization_zero',p))
const noPrime=invoke([i],[V(x,p,i)],eq(i,0),[e],['hyp'],apply('scope_factorization_nonprime',[x,p]))
const leZero=d=>change(t=>le(t,z),0,e,sym(d),zero(z))
lemma('scope_choose_factorization_le_log',[p,n,k],[],every([x,e,z],impl(C(n,k,x),V(x,p,e),L(p,n,z),le(e,z))),gens([x,e,z],intros(3,cases(le(e,z),Pr(p),cases(le(e,z),le(k,n),inRange,have(lt(n,k),notLe(k,n,'hyp'),leZero(vZero(n,x,e)))),leZero(noPrime)))))
const chosenBound=invoke([j,i,t],[C(n,k,j),V(j,p,i),L(p,n,t)],le(i,t),[x,e,z],['hyp','hyp','hyp'],use('scope_choose_factorization_le_log',p,n,k))
lemma('scope_choose_pow_factorization_le',[p,n,k],[lt(0,n)],every([x,e,w],impl(C(n,k,x),V(x,p,e),P(p,e,w),le(w,n))),gens([x,e,w],intros(3,readLog(p,n,z,apply('pow_le_at_log',[p,n,z,e,w],['hyp','hyp',chosenBound,'hyp'])))))


const zeroBound=trans(e,z,1,chosenBound,change(t=>le(t,1),0,z,sym(apply('log_on_zero',[p,z],[change(t=>L(p,t,z),n,0,'hyp','hyp')])),zero(1)))
lemma('scope_choose_factorization_le_one',[p,n,k],[],all(w,impl(P(p,2,w),lt(n,w),every([x,e],impl(C(n,k,x),V(x,p,e),le(e,1))))),gens([w],intro(intro(gens([x,e],intros(2,readLog(p,n,z,cases(le(e,1),eq(n,0),zeroBound,trans(e,z,1,chosenBound,unsucc(z,1,apply('log_lt_at_pow',[p,n,z,2,w],[pos(n),'hyp','hyp','hyp'])))))))))))
const powerUpper=invoke([i],[P(p,2,i)],lt(n,i),[w],['hyp'])
const oneExact=invoke([i],[P(p,2,i),lt(n,i)],every([k0,e0],impl(C(n,k,k0),V(k0,p,e0),le(e0,1))),[w],['hyp',powerUpper],use('scope_choose_factorization_le_one',p,n,k))
lemma('scope_choose_factorization_le_one_exact',[p,n,k],[all(w,imp(P(p,2,w),lt(n,w)))],every([x,e],impl(C(n,k,x),V(x,p,e),le(e,1))),gens([x,e],intros(2,readPower(p,2,w,invoke([k0,e0],[C(n,k,k0),V(k0,p,e0)],le(e0,1),[x,e],['hyp','hyp'],oneExact)))))





const quotientBound=(n,q,c)=>apply('le_quotient_iff',[n,p,c,q])
const quotientAt=eqLE(c,a,notLt(a,c,intro(conflict(n,mul(p,s(a)),'hyp',forward(le(s(a),c),le(mul(p,s(a)),n),quotientBound(n,s(a),c))))),reverse(le(a,c),le(mul(p,a),n),quotientBound(n,a,c)))
lemma('scope_choose_quotient_value_between',[p,n,a,c],[lt(0,p),le(mul(p,a),n),lt(n,mul(p,s(a))),Q(n,p,c)],eq(c,a),quotientAt)
const ffAtSmall=obtain(x,conj(F(a,x),V(x,p,f)),'hyp',unpack([F(a,x),V(x,p,f)],'hyp',invoke([i,e0],[F(a,i),V(i,p,e0)],eq(e0,0),[x,f],['hyp','hyp'],apply('scope_factorization_factorial_zero_of_lt',[p,a]))))
lemma('scope_choose_factfac_small',[p,a,f],[lt(a,p),FF(a,p,f)],eq(f,0),ffAtSmall)
const quotFixed=apply('scope_choose_quotient_value_between',[p,n,a,c],[pPos,'hyp','hyp','hyp'])
const smallQ=apply('scope_choose_factfac_small',[p,a,f],['hyp',change(t=>FF(t,p,f),c,a,quotFixed,'hyp')])
const ffFixed=via(add(f,c),qRec(n,c,e,f),rw(f,0,smallQ,rw(c,a,quotFixed)))
lemma('scope_choose_factfac_interval',[p,n,a,e],[Pr(p),lt(a,p),le(mul(p,a),n),lt(n,mul(p,s(a))),FF(n,p,e)],eq(e,a),readQ(n,p,c,readFF(c,p,f,ffFixed)))
const pLarge=notLe(p,2,intro(mp(eq(p,2),'hyp',eqLE(p,2,'hyp',bound(p)))))
const twoP=mul(2,p),threeP=mul(3,p)
const twoPLeN=convert(mul(p,2),n,add(p,p),add(k,l),plus(p,k,p,l,'hyp','hyp'),'ring','hyp')
const kUpper=notLe(twoP,k,intro(conflict(n,threeP,'hyp',convert(threeP,n,add(twoP,p),add(k,l),plus(twoP,k,p,l,'hyp','hyp'),'ring','hyp'))))
const lUpper=notLe(twoP,l,intro(conflict(n,threeP,'hyp',convert(threeP,n,add(p,twoP),add(k,l),plus(p,k,twoP,l,'hyp','hyp'),'ring','hyp'))))
const nFF2=apply('scope_choose_factfac_interval',[p,n,2,j],['hyp',pLarge,twoPLeN,change(t=>lt(n,t),threeP,mul(p,s(2)),'ring','hyp'),witness(w,both('hyp','hyp'))])
const kFF1=apply('scope_choose_factfac_interval',[p,k,1,f],['hyp',bound(p),convert(mul(p,1),k,p,k,'hyp'),change(t=>lt(k,t),twoP,mul(p,s(1)),'ring',kUpper),witness(y,both('hyp','hyp'))])
const lFF1=apply('scope_choose_factfac_interval',[p,l,1,g],['hyp',bound(p),convert(mul(p,1),l,p,l,'hyp'),change(t=>lt(l,t),twoP,mul(p,s(1)),'ring',lUpper),witness(u,both('hyp','hyp'))])
const leKN=change(t=>le(k,t),add(k,l),n,'hyp',convert(k,add(k,l),add(k,0),add(k,l),plus(k,k,0,l,refl(k),zero(l))))

const intervalE=apply('rp_zero_equal',[e],[cancel(e,0,2,convert(add(e,2),add(0,2),add(e,2),2,fromEq(add(e,2),2,via(add(e,add(f,g)),rw(f,1,kFF1,rw(g,1,lFF1)),j,sym(jEq),nFF2))))])
const intervalProof=readFact(n,w,readFact(k,y,readFact(l,u,readV(w,p,j,readV(y,p,f,readV(u,p,g,readV(mul(x,u),p,h,have(le(k,n),leKN,intervalE))))))))
lemma('scope_choose_factorization_zero_interval',[p,n,k,l],[Pr(p),neg(eq(p,2)),le(p,k),le(p,l),eq(add(k,l),n),lt(n,threeP)],every([x,e],impl(C(n,k,x),V(x,p,e),eq(e,0))),gens([x,e],intros(2,intervalProof)))
const subLower=invoke([i],[S(n,k,i)],le(p,i),[l],['hyp'])
const subSum=apply('sub_add_cancel',[n,k,l])
const inInterval=readSub(n,k,l,invoke([i,t],[C(n,k,i),V(i,p,t)],eq(t,0),[x,e],['hyp','hyp'],apply('scope_choose_factorization_zero_interval',[p,n,k,l],['hyp','hyp','hyp',subLower,subSum,'hyp'])))
lemma('scope_choose_factorization_zero_interval_exact',[p,n,k],[neg(eq(p,2)),le(p,k),all(l,imp(S(n,k,l),le(p,l))),lt(n,threeP)],every([x,e],impl(C(n,k,x),V(x,p,e),eq(e,0))),gens([x,e],intros(2,cases(eq(e,0),Pr(p),cases(eq(e,0),le(k,n),inInterval,have(lt(n,k),notLe(k,n,'hyp'),vZero(n,x,e))),noPrime))))
const pNot2=neg(eq(p,2))
const centralBig=lt(mul(2,n),mul(3,p))
const centralExclude=intro(conflict(mul(2,n),mul(3,p),'hyp',convert(mul(3,p),mul(2,n),mul(2,3),mul(2,n),times(2,2,3,n,refl(2),'hyp'),rw(p,2,'hyp'))))
const centralSub=gen(l,intro(change(t=>le(p,t),n,l,sym(apply('add_sub_cancel_left',[n,n,l],[change(t=>S(t,n,l),mul(2,n),add(n,n),'ring','hyp')])),'hyp')))
lemma('scope_choose_factorization_central_zero',[p,n],[lt(2,n),le(p,n),centralBig],every([x,e],impl(C(mul(2,n),n,x),V(x,p,e),eq(e,0))),gens([x,e],intros(2,invoke([i,t],[C(mul(2,n),n,i),V(i,p,t)],eq(t,0),[x,e],['hyp','hyp'],apply('scope_choose_factorization_zero_interval_exact',[p,mul(2,n),n],[centralExclude,'hyp',centralSub,'hyp'])))))




const quotientSumLow=(n,k,l)=>reverse(le(add(a,b),c),le(mul(p,add(a,b)),n),apply('le_quotient_iff',[n,p,c,add(a,b)]),convert(mul(p,add(a,b)),n,add(mul(p,a),mul(p,b)),add(k,l),plus(mul(p,a),k,mul(p,b),l,apply('quotient_lower',[k,p,a]),apply('quotient_lower',[l,p,b])),'ring','hyp'))
const nocarryUpper=n=>change(t=>lt(t,mul(p,s(carry(a,b)))),carry(k,l),s(n),congr(t,s(t),add(k,l),n),sumUpper)
const nocarryProducts=n=>change(t=>lt(t,mul(s(carry(a,b)),p)),s(n),mul(s(c),p),via(mul(p,s(c)),'hyp','ring'),change(t=>lt(s(n),t),mul(p,s(carry(a,b))),mul(s(carry(a,b)),p),'ring',nocarryUpper(n)))
const quotientSumHigh=n=>unsucc(c,add(a,b),unsucc(s(c),s(add(a,b)),cancelMulLt(s(c),s(carry(a,b)),p,nocarryProducts(n))))
lemma('scope_choose_quotient_sum_nocarry',[p,n,k,l,a,b,c],[lt(0,p),eq(add(k,l),n),Q(k,p,a),Q(l,p,b),Q(n,p,c),eq(s(n),mul(p,s(c)))],eq(c,add(a,b)),eqLE(c,add(a,b),quotientSumHigh(n),quotientSumLow(n,k,l)))





import {powPos} from '../../tools/fact.mjs'
import {nextPower,zeroPower} from '../../tools/power.mjs'
const boundaryLower=unsucc(mul(p,a),n,convert(s(mul(p,a)),s(n),add(mul(p,a),1),add(mul(p,a),p),plus(mul(p,a),mul(p,a),1,p,refl(mul(p,a)),'hyp'),'ring',via(mul(p,s(a)),'ring',sym())))
const boundaryUpper=change(t=>lt(n,t),s(n),mul(p,s(a)),'hyp',refl(s(n)))
lemma('scope_choose_quotient_pred_power',[p,n,a,c],[lt(0,p),eq(s(n),mul(p,s(a))),Q(n,p,c)],eq(c,a),apply('scope_choose_quotient_value_between',[p,n,a,c],['hyp',boundaryLower,boundaryUpper,'hyp']))
const powerProp=r=>{const [w,n,k,l,e,f,g]=vars('powW powN powK powL powE powF powG');return every([w,n,k,l,e,f,g],impl(P(p,r,w),eq(s(n),w),eq(add(k,l),n),FF(n,p,e),FF(k,p,f),FF(l,p,g),eq(e,add(f,g))))}
const powerZeroN=apply('rp_zero_equal',[n],[unsucc(n,0,fromEq(s(n),1,via(w,'hyp',zeroPower(p,w,'hyp'))))])

const zeroPart=(a,b)=>apply('rp_zero_equal',[a],[trans(a,add(a,b),0,convert(a,add(a,b),add(a,0),add(a,b),plus(a,a,0,b,refl(a),zero(b))),fromEq(add(a,b),0,via(add(k,l),'ring',n,'hyp',powerZeroN)))])
const fzero=(n,e,d)=>apply('scope_factorization_factfac_zero',[p,e],[change(t=>FF(t,p,e),n,0,d,'hyp')])
const powerBase=gens([w,n,k,l,e,f,g],intros(6,via(0,fzero(n,e,powerZeroN),rw(f,0,fzero(k,f,zeroPart(k,l)),rw(g,0,fzero(l,g,zeroPart(l,k)))))))


const powBoundary=r=>via(w,'hyp',mul(u,p),nextPower(p,r,u,w,'hyp','hyp'),'ring')
const predBoundary=r=>via(mul(p,u),powBoundary(r),congr(t,mul(p,t),u,s(i),'hyp'))
const quotPred=r=>apply('scope_choose_quotient_pred_power',[p,n,i,c],[pPos,predBoundary(r),'hyp'])
const boundaryAtQ=r=>change(t=>eq(s(n),mul(p,s(t))),i,c,sym(quotPred(r)),predBoundary(r))
const qAdd=r=>apply('scope_choose_quotient_sum_nocarry',[p,n,k,l,a,b,c],[pPos,'hyp','hyp','hyp','hyp',boundaryAtQ(r)])
const [w0,n0,k1,l1,e1,f1,g1]=vars('priorW priorN priorK priorL priorE priorF priorG')
const oldPower=r=>invoke([w0,n0,k1,l1,e1,f1,g1],[P(p,r,w0),eq(s(n0),w0),eq(add(k1,l1),n0),FF(n0,p,e1),FF(k1,p,f1),FF(l1,p,g1)],eq(e1,add(f1,g1)),[u,c,a,b,ee,ff,gg],['hyp',via(s(i),congr(t,s(t),c,i,quotPred(r)),sym()),sym(qAdd(r)),'hyp','hyp','hyp'])
const nocarryStepEq=r=>via(add(ee,c),qRec(n,c,e,ee),add(add(ff,gg),add(a,b)),rw(ee,add(ff,gg),oldPower(r),rw(c,add(a,b),qAdd(r))),add(add(ff,a),add(gg,b)),'ring',rw(f,add(ff,a),qRec(k,a,f,ff),rw(g,add(gg,b),qRec(l,b,g,gg))))
const nocarryStep=r=>gens([w,n,k,l,e,f,g],intros(6,readPower(p,r,u,obtain(i,eq(u,s(i)),posPred(u,powPos(p,r,u,weaken(1,p,bound(p)),'hyp')),readQ(n,p,c,readQ(k,p,a,readQ(l,p,b,readFF(c,p,ee,readFF(a,p,ff,readFF(b,p,gg,nocarryStepEq(r)))))))))))
const rr=v('powExponent')
lemma('scope_choose_factfac_nocarry_power',[p],[Pr(p)],all(rr,powerProp(rr)),induct(rr,powerBase,nocarryStep(rr)))




const noCarryFF=invoke([w0,n0,k1,l1,e1,f1,g1],[P(p,rr,w0),eq(s(n0),w0),eq(add(k1,l1),n0),FF(n0,p,e1),FF(k1,p,f1),FF(l1,p,g1)],eq(e1,add(f1,g1)),[i,n,k,l,j,f,g],['hyp','hyp','hyp',witness(w,both('hyp','hyp')),witness(y,both('hyp','hyp')),witness(u,both('hyp','hyp'))],invoke([t],[],powerProp(t),[rr],[],apply('scope_choose_factfac_nocarry_power',[p])))
const noCarryE=apply('rp_zero_equal',[e],[cancel(e,0,add(f,g),convert(add(e,add(f,g)),add(0,add(f,g)),j,add(f,g),fromEq(j,add(f,g),noCarryFF),sym(jEq),'ring'))])
const noCarryRange=gap(l,k,n,readFact(n,w,readFact(k,y,readFact(l,u,readV(w,p,j,readV(y,p,f,readV(u,p,g,readV(mul(x,u),p,h,noCarryE))))))))
lemma('scope_choose_factorization_nocarry_power',[p,rr,i,n,k],[Pr(p),P(p,rr,i),eq(s(n),i),le(k,n)],every([x,e],impl(C(n,k,x),V(x,p,e),eq(e,0))),gens([x,e],intros(2,noCarryRange)))
const powBound=r=>{const q=v('powBoundArg');return all(q,imp(P(p,r,q),le(k,q)))}
const kBound=invoke([i],[P(p,rr,i)],le(k,i),[n],['hyp'])
const nPos=powPos(p,rr,n,weaken(1,p,bound(p)),'hyp')
const smallK=unsucc(l,a,change(t=>le(s(l),t),n,s(a),'hyp',change(t=>le(t,n),k,s(l),'hyp',kBound)))
const beforeChoose=invoke([i,t],[C(a,l,i),V(i,p,t)],eq(t,0),[y,f],['hyp','hyp'],apply('scope_choose_factorization_nocarry_power',[p,rr,n,a,l],['hyp','hyp',sym(),smallK]))
const fullChoosePos=apply('choose_positive',[n,k,x],[kBound,'hyp'])
const beforeChoosePos=apply('choose_positive',[a,l,y],[smallK,'hyp'])
const raisedEq=via(mul(s(a),y),congr(t,mul(t,y),n,s(a),'hyp'),mul(x,s(l)),apply('choose_raise',[a,l,y,x],['hyp',change(t=>C(t,s(l),x),n,s(a),'hyp',change(t=>C(n,t,x),k,s(l),'hyp','hyp'))]),congr(t,mul(x,t),s(l),k,sym()))
const nExp=invoke([i,t],[P(p,rr,i),V(i,p,t)],eq(t,rr),[n,j],['hyp','hyp'],apply('scope_factorization_prime_pow_self',[p,rr]))
const expLeft=mulExp(n,y,h,j,f,nonzero(n,nPos),nonzero(y,beforeChoosePos))
const expRight=mulExp(x,k,h,e,g,nonzero(x,fullChoosePos),'hyp',change(t=>V(t,p,h),mul(n,y),mul(x,k),raisedEq,'hyp'))
const primePowRes=via(h,sym(expRight),add(j,f),expLeft,rw(j,rr,nExp,rw(f,0,beforeChoose)))
const readChoose=(a,b,y,body)=>obtain(y,C(a,b,y),use('choose_total',a,b),body)
const primePowProof=obtain(a,eq(n,s(a)),posPred(n,nPos),obtain(l,eq(k,s(l)),prev(k),readChoose(a,l,y,readV(y,p,f,readV(n,p,j,readV(mul(n,y),p,h,primePowRes))))))
lemma('scope_choose_factorization_prime_pow_add',[p,rr,k],[Pr(p),powBound(rr),neg(eq(k,0))],every([n,x,e,g],impl(P(p,rr,n),C(n,k,x),V(x,p,e),V(k,p,g),eq(add(e,g),rr))),gens([n,x,e,g],intros(4,primePowProof)))
const primePowEq=invoke([i,t,e0,g0],[P(p,rr,i),C(i,k,t),V(t,p,e0),V(k,p,g0)],eq(add(e0,g0),rr),[n,x,e,g],['hyp','hyp','hyp','hyp'],apply('scope_choose_factorization_prime_pow_add',[p,rr,k]))
const subEqPrime=apply('add_sub_cancel',[e,g,z],[change(t=>S(t,g,z),rr,add(e,g),sym(primePowEq),'hyp')])
lemma('scope_choose_factorization_prime_pow_sub',[p,rr,k],[Pr(p),powBound(rr),neg(eq(k,0))],every([n,x,e,g,z],impl(P(p,rr,n),C(n,k,x),V(x,p,e),V(k,p,g),S(rr,g,z),eq(e,z))),gens([n,x,e,g,z],intros(5,sym(subEqPrime))))
export const helpers=[...prior,...[...entries].filter(([id])=>id.startsWith('scope_choose_')).map(([id,r])=>[id,r.formula,r.script])]


