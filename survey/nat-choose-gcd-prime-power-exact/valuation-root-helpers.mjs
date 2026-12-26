import {helpers as prior} from './minfac-mixed.mjs'
import {minFac,minAt} from './minfac-helpers.mjs'
import {factorization as F,facAt} from '../../survey/nat-factorization-range-product-exact/factorization-helpers.mjs'
import {valuation as V,valAt} from '../../survey/nat-valuation-more/valuation-helpers-next.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt} from '../../tools/order.mjs'
import {divides as dvd,prime as Pr,either} from '../../tools/sequence.mjs'
import {reverse,forward,pos,iff,dvdLE} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {power as P,quotient as Q,factorial as Fac,coprime as C} from '../../tools/graphs.mjs'
import {dividesThrough,selfDvd} from '../../tools/euclid.mjs'
import {onePower} from '../../tools/power.mjs'
import {withPrime} from '../../tools/prime-divisors.mjs'
const [p,n,k,m,e,x,y,d,q,j,l,a,b,z,r]=vars('vrP vrN vrK vrM vrE vrX vrY vrD vrQ vrJ vrL vrA vrB vrZ vrR')
export const powDiv=(p,n,k)=>{const u=v('pwr');return all(u,imp(P(p,k,u),dvd(u,n)))}
const valLow=(p,n,k)=>valAt(p,n,e=>le(k,e))
lemma('scope_valuation_prime_self',[p],[Pr(p)],valAt(p,p,e=>eq(e,1)),apply('scope_valuation_val_base',[p],[bound(p)]))
const dvdZeroN=gen(x,intro(change(t=>dvd(x,t),0,n,sym(),witness(0,'ring'))))
const nonzeroForward=intro(forward(powDiv(p,n,k),valLow(p,n,k),apply('scope_valuation_pow_dvd_iff_ne_one',[p,k,n],['hyp','hyp'])))
const zeroOrVal= either(eq(n,0),valLow(p,n,k))
const dvdForward=intro(intro(forward(powDiv(p,n,k),valLow(p,n,k),apply('scope_valuation_pow_dvd_iff_ne_one',[p,k,n]))))
const dvdReverse=intro(cases(powDiv(p,n,k),eq(n,0),dvdZeroN,reverse(powDiv(p,n,k),valLow(p,n,k),apply('scope_valuation_pow_dvd_iff_ne_one',[p,k,n]),mp(neg(eq(n,0)),'hyp'))))
lemma('scope_valuation_pow_dvd_iff_zero_or',[p,k,n],[neg(eq(p,1))],iff(powDiv(p,n,k),zeroOrVal),both(dvdForward,dvdReverse))
const pNeOne=intro(mp(lt(1,1),use('lt_irrefl',1),change(t=>lt(1,t),p,1,'hyp',bound(p))))
lemma('scope_valuation_prime_pow_dvd_iff_zero_or',[p,k,n],[Pr(p)],iff(powDiv(p,n,k),zeroOrVal),apply('scope_valuation_pow_dvd_iff_zero_or',[p,k,n],[pNeOne]))
const valZero=valAt(p,n,e=>eq(e,0))
const valZeroRhs=either(eq(p,1),either(eq(n,0),neg(dvd(p,n))))
// power_at_one is itself a predicate; use functionality for the chosen output.
import {samePower} from '../../tools/recursion.mjs'
const oneDiv=gen(x,intro(change(t=>dvd(t,n),p,x,sym(samePower(p,1,x,p,'hyp',onePower(p))),'hyp')))
const valPos=forward(powDiv(p,n,1),valLow(p,n,1),apply('scope_valuation_pow_dvd_iff_ne_one',[p,1,n]),oneDiv)
const fromZero=intro(intro(intro(intro(obtain(e,V(p,n,e),use('scope_valuation_val_total',p,n),mp(lt(0,0),use('lt_irrefl',0),change(t=>lt(0,t),e,0,invoke([j],[V(p,n,j)],eq(j,0),[e]),invoke([j],[V(p,n,j)],le(1,j),[e],['hyp'],valPos))))))))
const toZero=intro(cases(valZero,eq(p,1),apply('scope_valuation_val_small',[p,n],[fromEq(p,1)]),cases(valZero,eq(n,0),gen(e,intro(invoke([j],[V(p,0,j)],eq(j,0),[e],[change(t=>V(p,t,e),n,0,'hyp','hyp')],use('scope_valuation_val_zero_right',p)))),apply('scope_valuation_val_of_not_dvd',[p,n],[mp(neg(eq(n,0)),mp(neg(eq(p,1)),'hyp'))]))))
lemma('scope_valuation_zero_iff',[p,n],[],iff(valZero,valZeroRhs),both(fromZero,toZero))
const facZero=facAt(n,p,e=>eq(e,0))
const facZeroRhs=either(neg(Pr(p)),either(neg(dvd(p,n)),eq(n,0)))
const facZeroForward=intro(intro(intro(['dne',intro(obtain(e,F(n,p,e),use('scope_factorization_total',n,p),mp(lt(0,0),use('lt_irrefl',0),change(t=>lt(0,t),e,0,invoke([j],[F(n,p,j)],eq(j,0),[e]),invoke([j],[F(n,p,j)],lt(0,j),[e],['hyp'],apply('scope_factorization_pos_of_dvd',[n,p],[['dne','hyp'],'hyp',['dne','hyp']]))))))])))
// Explicitly keep the double-negated premises available when unpacking either.
const pDne=intro(mp(Pr(p),'hyp','hyp'))
const dDne=intro(mp(dvd(p,n),'hyp','hyp'))
const n0FromRhs=mp(neg(neg(dvd(p,n))),mp(neg(neg(Pr(p))),'hyp',pDne),dDne)
const zeroBack=intro(cases(facZero,Pr(p),cases(facZero,dvd(p,n),gen(e,intro(invoke([j],[F(0,p,j)],eq(j,0),[e],[change(t=>F(t,p,e),n,0,n0FromRhs,'hyp')],use('scope_factorization_zero',p)))),apply('scope_factorization_eq_zero_of_not_dvd',[n,p])),apply('scope_factorization_nonprime',[n,p])))
lemma('scope_factorization_zero_iff_flat',[n,p],[],iff(facZero,facZeroRhs),both(facZeroForward,zeroBack))
// The actual minFac division graph is complete on k+2, including k=0.
const N=add(k,2)
const nLarge=convert(2,N,add(2,0),add(2,k),plus(2,2,0,k,refl(2),zero(k)))
const NneOne=intro(mp(lt(1,1),use('lt_irrefl',1),change(t=>lt(1,t),N,1,'hyp',nLarge)))
const mPrime=invoke([j],[minFac(N,j)],Pr(j),[m],['hyp'],apply('scope_minfac_prime',[N],[NneOne]))
const prod=apply('scope_minfac_quotient_product',[N,m,q])
const qNz=intro(mp(eq(N,0),nonzero(N,leLt(0,1,N,zero(1),nLarge)),via(mul(m,q),sym(prod),mul(m,0),congr(j,mul(m,j),q,0),'ring')))
const qLess=change(t=>lt(q,t),mul(m,q),N,prod,change(t=>lt(t,mul(m,q)),mul(1,q),q,'ring',timesLt(1,m,q,q,bound(m,mPrime),pos(q,qNz),refl(q))))
lemma('scope_minfac_factors_lemma',[k],[],every([m,q],impl(minFac(N,m),Q(N,m,q),lt(q,N))),gens([m,q],intros(2,qLess)))
import {log as L,maximum as Max} from '../../tools/graphs.mjs'
import {readPower} from '../../tools/recursion.mjs'
import {stepPower,powerValue,nextPower} from '../../tools/power.mjs'
const A=add(n,1)
const Anz=nonzero(A,change(t=>lt(0,t),s(n),A,'ring',posSucc(n)))
const pBig=bound(p)
const eLeZ=apply('scope_valuation_val_le_log',[p,A])
const zGrowing=apply('log_increasing',[p,n,A,l,z],[change(t=>le(n,t),s(n),A,'ring',use('le_succ',n)),'hyp','hyp'])
const valLe=invoke([j,m],[V(p,A,j),L(p,A,m)],le(j,m),[e,z],['hyp','hyp'],eLeZ)
const maxEqL=via(l,apply('max_of_ge',[l,e,r],['hyp',change(t=>le(e,t),z,l,sym(),valLe)]),'hyp')
const pPowUpper=apply('pow_le_at_log',[p,A,z,z,x],[pos(A,Anz),'hyp',refl(z),'hyp'])
const pPowLower=apply('lt_pow_at_log',[p,n,l,z,x],[pBig,'hyp',strict(l,z,zGrowing,'hyp'),'hyp'])
const powEqA=eqLE(x,A,pPowUpper,change(t=>le(t,x),s(n),A,'ring',pPowLower))
const valEqZ=readPower(p,z,x,invoke([j,k],[P(p,z,j),V(p,j,k)],eq(k,z),[x,e],['hyp',change(t=>V(p,t,e),A,x,sym(powEqA),'hyp')],apply('scope_valuation_val_base_pow',[p,z],[pBig])))
const maxEqE=have(eq(e,z),valEqZ,via(e,apply('max_of_le',[l,e,r],['hyp',change(t=>le(l,t),z,e,sym(),zGrowing)]),'hyp'))
lemma('scope_valuation_max_log_succ',[p,n],[Pr(p)],every([l,e,r,z],impl(L(p,n,l),V(p,A,e),Max(l,e,r),L(p,A,z),eq(r,z))),gens([l,e,r,z],intros(4,cases(eq(r,z),eq(l,z),maxEqL,maxEqE))))
const vxLeN=apply('pow_le_at_log',[2,n,z,z,x],[pos(n),'hyp',refl(z),'hyp'])
const xLtA=change(t=>lt(x,t),s(n),A,'ring',succLe(x,n,vxLeN))
const stepPow=stepPower(2,z,x,'hyp')
const upperNext=apply('lt_pow_at_log',[2,n,z,s(z),mul(x,2)],[refl(2),'hyp',refl(s(z)),stepPow])
const zValLow=gen(j,intro(fromEq(z,j,via(e,'hyp',apply('scope_valuation_val_unique',[2,A,e,j])))))
const powDvd=invoke([j],[P(2,z,j)],dvd(j,A),[x],['hyp'],reverse(powDiv(2,A,z),valLow(2,A,z),apply('scope_valuation_pow_dvd_iff_big',[2,z,A],[refl(2),Anz]),zValLow))
const dNz=intro(mp(eq(A,0),Anz,via(mul(x,d),sym(),mul(x,0),congr(j,mul(x,j),d,0),'ring')))
const dNu=intro(mp(lt(x,x),use('lt_irrefl',x),change(t=>lt(x,t),A,x,sym(via(mul(x,1),sym('ring'),mul(x,d),congr(j,mul(x,j),1,d,sym()),'hyp')),xLtA)))
const dLow=strict(1,d,pos(d,dNz),intro(mp(eq(d,1),dNu,sym())))
const aLow=change(t=>le(mul(x,2),t),mul(x,d),A,'hyp',times(x,x,2,d,refl(x),dLow))
const aHigh=change(t=>le(t,mul(x,2)),s(n),A,'ring',upperNext)
const powSuccA=powerValue(2,s(z),mul(x,2),A,eqLE(mul(x,2),A,aLow,aHigh),stepPow)
const valSucc=invoke([j,k],[P(2,s(z),j),V(2,j,k)],eq(k,s(z)),[A,e],[powSuccA,'hyp'],apply('scope_valuation_val_base_pow',[2,s(z)],[refl(2)]))
const logNeProof=readPower(2,z,x,obtain(d,eq(mul(x,d),A),powDvd,mp(eq(z,s(z)),ne(z,s(z),refl(s(z))),via(e,'hyp',valSucc))))
lemma('scope_valuation_log2_ne_succ',[n],[neg(eq(n,0))],every([z,e],impl(L(2,n,z),V(2,A,e),neg(eq(z,e)))),gens([z,e],intros(2,intro(logNeProof))))
const nePrem=every([z,e],impl(L(2,n,z),V(2,A,e),eq(z,e)))
const neContra=obtain(e,V(2,A,e),use('scope_valuation_val_total',2,A),obtain(z,L(2,n,z),use('log_total',2,n),mp(eq(z,e),invoke([j,k],[L(2,n,j),V(2,A,k)],neg(eq(j,k)),[z,e],['hyp','hyp'],apply('scope_valuation_log2_ne_succ',[n])),invoke([j,k],[L(2,n,j),V(2,A,k)],eq(j,k),[z,e]))))
lemma('scope_valuation_log2_ne_succ_flat',[n],[neg(eq(n,0)),nePrem],'bot',neContra)
import {powPos} from '../../tools/fact.mjs'
import {cancelMulLt} from '../../tools/order.mjs'
const lowerMul=change(t=>lt(mul(p,k),t),n,mul(p,d),sym(),'hyp')
const upperMul=change(t=>lt(t,mul(p,add(k,1))),n,mul(p,d),sym(),'hyp')
const ltKD=cancelMulLt(k,d,p,change(t=>lt(mul(k,p),t),mul(p,d),mul(d,p),'ring',change(t=>lt(t,mul(p,d)),mul(p,k),mul(k,p),'ring',lowerMul)))
const dLtK=cancelMulLt(d,s(k),p,change(t=>lt(mul(d,p),t),mul(p,add(k,1)),mul(s(k),p),'ring',change(t=>lt(t,mul(p,add(k,1))),mul(p,d),mul(d,p),'ring',upperMul)))
const intervalNotDvd=intro(obtain(d,eq(mul(p,d),n),'hyp',conflict(d,s(k),dLtK,ltKD)))
lemma('scope_valuation_between_multiples',[p,n,k],[lt(mul(p,k),n),lt(n,mul(p,add(k,1)))],valAt(p,n,e=>eq(e,0)),apply('scope_valuation_val_of_not_dvd',[p,n],[intervalNotDvd]))
const exponentBound=k=>all(x,imp(P(p,s(s(k)),x),le(add(p,s(s(k))),x)))
const basePow=samePower(p,2,x,mul(p,p),'hyp',use('power_at_two',p))
const pPlus2=trans(add(p,2),add(p,p),mul(p,p),plus(p,p,2,p,refl(p),'hyp'),convert(add(p,p),mul(p,p),mul(2,p),mul(p,p),times(2,p,p,p,'hyp',refl(p))))
const expBase=gen(x,intro(change(t=>le(add(p,2),t),mul(p,p),x,sym(basePow),pPlus2)))
const ek=s(s(k))
const ihPower=invoke([j],[P(p,ek,j)],le(add(p,ek),j),[y])
const yPos=powPos(p,ek,y,weaken(1,p))
const nextVal=nextPower(p,ek,y,x,'hyp','hyp')
const yPlusOne=trans(add(y,1),add(y,y),mul(y,p),plus(y,y,1,y,refl(y),yPos),convert(add(y,y),mul(y,p),mul(y,2),mul(y,p),times(y,y,2,p,refl(y),'hyp')))
const expStep=gen(x,intro(readPower(p,ek,y,change(t=>le(add(p,s(ek)),t),mul(y,p),x,sym(nextVal),trans(add(p,s(ek)),add(y,1),mul(y,p),convert(add(p,s(ek)),add(y,1),s(add(p,ek)),s(y),succLe(add(p,ek),y,ihPower)),yPlusOne)))))
lemma('scope_valuation_power_exp_add_bound',[p],[le(2,p)],all(k,exponentBound(k)),induct(k,expBase,expStep))
const eZeroCase=change(t=>le(add(t,p),n),0,e,sym(),convert(add(0,p),n,p,n,weaken(p,n)))
const eOneCase=change(t=>le(add(t,p),n),1,e,sym(),convert(add(1,p),n,s(p),n,'hyp'))
const eLarge=strict(1,e,pos(e),intro(mp(eq(e,1),'hyp',sym())))
const vLow=gen(j,intro(fromEq(e,j,apply('scope_valuation_val_unique',[p,n,e,j]))))
const dPower=invoke([j],[P(p,e,j)],dvd(j,n),[x],['hyp'],reverse(powDiv(p,n,e),valLow(p,n,e),apply('scope_valuation_pow_dvd_iff_big',[p,e,n],[bound(p),nonzero(n,leLt(0,p,n,zero(p),'hyp'))]),vLow))
const eBound=obtain(k,eq(add(2,k),e),eLarge,readPower(p,e,x,trans(add(p,e),x,n,change(t=>le(add(p,t),x),s(s(k)),e,via(add(2,k),'ring','hyp'),invoke([j,l],[P(p,s(s(j)),l)],le(add(p,s(s(j))),l),[k,x],[change(t=>P(p,t,x),e,s(s(k)),via(add(2,k),sym(), 'ring'),'hyp')],apply('scope_valuation_power_exp_add_bound',[p],[bound(p)]))),dvdLE(x,n,dPower,nonzero(n,leLt(0,p,n,zero(p),'hyp'))))))
const eBoundComm=change(t=>le(t,n),add(p,e),add(e,p),'ring',eBound)
lemma('scope_valuation_add_le_self',[p,n],[Pr(p),lt(p,n)],valAt(p,n,e=>le(add(e,p),n)),gen(e,intro(cases(le(add(e,p),n),eq(e,0),eZeroCase,cases(le(add(e,p),n),eq(e,1),eOneCase,eBoundComm)))))
const coprimeFac=(m,n)=>all(x,imp(Fac(n,x),C(m,x)))
const minGreater=(m,n)=>minAt(m,q=>lt(n,q))
const qPrime=invoke([j],[minFac(m,j)],Pr(j),[q],['hyp'],apply('scope_minfac_prime',[m]))
const qDivM=invoke([j],[minFac(m,j)],dvd(j,m),[q],['hyp'],use('scope_minfac_dvd',m))
const qDivF=invoke([j],[Fac(n,j)],dvd(q,j),[x],['hyp'],apply('nat_dvd_factorial',[q,n],[weaken(1,q,bound(q,qPrime)),'hyp']))
const forwardCop=gen(q,intro(notLe(q,n,intro(obtain(x,Fac(n,x),use('factorial_total',n),mp(eq(q,1),intro(mp(lt(1,1),use('lt_irrefl',1),change(t=>lt(1,t),q,1,'hyp',bound(q,qPrime)))),apply('nat_eq_one_of_dvd_coprimes',[m,x,q],[invoke([j],[Fac(n,j)],C(m,j),[x]),qDivM,qDivF])))))))
const pLeMin=invoke([j],[minFac(m,j)],le(j,p),[q],['hyp'],apply('scope_minfac_le_of_dvd',[m,p],[bound(p),'hyp']))
const nLtP=ltLe(n,q,p,invoke([j],[minFac(m,j)],lt(n,j),[q]),pLeMin)
const pCoprimeF=invoke([j],[Fac(n,j)],C(p,j),[x],['hyp'],apply('nat_prime_coprime_factorial_of_lt',[p,n],['hyp',nLtP]))
const ndvdP=intro(mp(eq(p,1),intro(mp(lt(1,1),use('lt_irrefl',1),change(t=>lt(1,t),p,1,'hyp',bound(p)))),apply('nat_eq_one_of_dvd_coprimes',[p,x,p],[pCoprimeF,selfDvd(p),'hyp'])))
const backwardCop=gen(x,intro(apply('coprime_of_no_common_prime',[m,x],[gen(p,intros(2,obtain(q,minFac(m,q),use('scope_minfac_total',m),ndvdP)))])))
lemma('scope_minfac_coprime_factorial',[m,n],[neg(eq(m,1))],iff(coprimeFac(m,n),minGreater(m,n)),both(intro(forwardCop),intro(backwardCop)))
const intervalPrem=[lt(mul(p,k),n),lt(n,mul(p,add(k,1)))]
lemma('scope_valuation_between_multiples_and',[p,n,k],[and(...intervalPrem)],valAt(p,n,e=>eq(e,0)),unpack(intervalPrem,'hyp',apply('scope_valuation_between_multiples',[p,n,k])))
export const helpers=[...prior,...[...entries].filter(([id])=>/^scope_(valuation_prime_self|valuation_pow_dvd_iff_zero_or|valuation_prime_pow_dvd_iff_zero_or|valuation_zero_iff|factorization_zero_iff_flat|minfac_factors_lemma|valuation_max_log_succ|valuation_log2_ne_succ|valuation_log2_ne_succ_flat|valuation_between_multiples|valuation_between_multiples_and|valuation_power_exp_add_bound|valuation_add_le_self|minfac_coprime_factorial)$/.test(id)).map(([id,r])=>[id,r.formula,r.script])]
