import {helpers as prior,powDiv} from './valuation-root-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt} from '../../tools/order.mjs'
import {divides as dvd,prime as Pr,either} from '../../tools/sequence.mjs'
import {reverse,forward,pos,iff,dvdLE} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {power as P} from '../../tools/graphs.mjs'
import {dividesThrough,selfDvd} from '../../tools/euclid.mjs'
import {onePower,zeroPower,nextPower,setPower} from '../../tools/power.mjs'
import {readPower} from '../../tools/recursion.mjs'
import {withPrime} from '../../tools/prime-divisors.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
const [p,m,d,x,q,c,y,w,j,k,l,r,z,b]=vars('pwPrime pwExp pwDivisor pwValue pwOtherPrime pwC pwY pwW pwI pwK pwL pwR pwZ pwB')
const dividesPow=(p,d,k)=>{const u=v('powerOut');return all(u,imp(P(p,k,u),dvd(d,u)))}
const rep=(p,d,k)=>{const u=v('repPower');return all(u,imp(P(p,k,u),eq(d,u)))}
const repBound=(p,m,d)=>{const j=v('exponentWitness');return ex(j,and(le(j,m),rep(p,d,j)))}
const indProp=m=>every([d,x],impl(P(p,m,x),dvd(d,x),repBound(p,m,d)))
const repOne=gen(y,intro(via(1,'hyp',sym(zeroPower(p,y,'hyp')))))
const dOneBase=apply('dvd_one',[d],[change(t=>dvd(d,t),x,1,zeroPower(p,x,'hyp'),'hyp')])
const base=gens([d,x],intros(2,have(eq(d,1),dOneBase,witness(0,both(zero(0),repOne)))))
const qDvdX=dividesThrough(q,d,x)
const qDvdP=invoke([j,l],[P(p,j,l),dvd(q,l)],dvd(q,p),[s(m),x],['hyp',qDvdX],apply('scope_minfac_prime_dvd_pow',[q,p]))
const qEqP=forward(dvd(q,p),eq(q,p),apply('nat_prime_dvd_prime_iff_eq',[q,p]),qDvdP)
const pDvdD=change(t=>dvd(t,d),q,p,qEqP,'hyp')
const deq=eq(mul(p,c),d)
const xeq=nextPower(p,m,y,x,'hyp','hyp')
const productCancel=via(mul(mul(p,c),w),'ring',mul(d,w),congr(j,mul(j,w),mul(p,c),d),x,'hyp',xeq)
const cDvdY=obtain(w,eq(mul(d,w),x),'hyp',witness(w,mulCancel(mul(c,w),y,p,productCancel,nonzero(p,weaken(1,p,bound(p))))))
const ihRep=invoke([j,l],[P(p,m,l),dvd(j,l)],repBound(p,m,j),[c,y],['hyp',cDvdY])
const bEqC=invoke([l],[P(p,j,l)],eq(c,l),[b])
const congrRep=gen(z,intro(readPower(p,j,b,via(mul(p,c),sym(),mul(p,b),congr(l,mul(p,l),c,b,bEqC),mul(b,p),'ring',sym(nextPower(p,j,b,z,'hyp','hyp'))))))
const nextRep=obtain(j,and(le(j,m),rep(p,c,j)),ihRep,unpack([le(j,m),rep(p,c,j)],'hyp',witness(s(j),both(succLe(j,m),congrRep))))
const stepNonone=withPrime(d,q,obtain(c,deq,pDvdD,readPower(p,m,y,nextRep)))
const step=gens([d,x],intros(2,cases(repBound(p,s(m),d),eq(d,1),witness(0,both(zero(s(m)),repOne)),stepNonone)))
lemma('scope_prime_power_divisor_induct',[p],[Pr(p)],all(m,indProp(m)),induct(m,base,step))
const powDvdForward=readPower(p,m,x,invoke([j,l,r],[P(p,j,r),dvd(l,r)],repBound(p,j,l),[m,d,x],['hyp',invoke([j],[P(p,m,j)],dvd(d,j),[x])],apply('scope_prime_power_divisor_induct',[p])))
const powDvdBackward=gen(x,intro(obtain(j,and(le(j,m),rep(p,d,j)),'hyp',unpack([le(j,m),rep(p,d,j)],'hyp',readPower(p,j,y,change(t=>dvd(t,x),y,d,sym(invoke([k],[P(p,j,k)],eq(d,k),[y])),apply('power_dvd_of_le',[p,j,m,y,x])))))))
lemma('scope_prime_power_divisor_iff',[p,m,d],[Pr(p)],iff(dividesPow(p,d,m),repBound(p,m,d)),both(intro(powDvdForward),intro(powDvdBackward)))
const lowPrem=neg(dividesPow(p,d,k)),upPrem=dividesPow(p,d,add(k,1))
const upPremS=gen(x,intro(invoke([j],[P(p,add(k,1),j)],dvd(d,j),[x],[setPower(p,s(k),add(k,1),x,'ring','hyp')])))
const eqExp=eqLE(j,s(k),'hyp',notLe(j,k,intro(mp(dividesPow(p,d,k),'hyp',reverse(dividesPow(p,d,k),repBound(p,k,d),apply('scope_prime_power_divisor_iff',[p,k,d]),witness(j,both('hyp','hyp')))))))
const leastPowerProof=obtain(j,and(le(j,s(k)),rep(p,d,j)),forward(dividesPow(p,d,s(k)),repBound(p,s(k),d),apply('scope_prime_power_divisor_iff',[p,s(k),d]),upPremS),unpack([le(j,s(k)),rep(p,d,j)],'hyp',gen(x,intro(invoke([l],[P(p,j,l)],eq(d,l),[x],[setPower(p,add(k,1),j,x,via(s(k),'ring',sym(eqExp)),'hyp')])))))
lemma('scope_prime_power_least_divisor',[d,p,k],[Pr(p),lowPrem,upPrem],rep(p,d,add(k,1)),leastPowerProof)
import {nonunitDvd} from '../../tools/prime.mjs'
import {samePower} from '../../tools/recursion.mjs'
const sq=mul(p,p)
const mulEq=eq(mul(x,y),sq)
const pDivXCase=obtain(c,eq(mul(p,c),x),'hyp',have(eq(mul(c,y),p),mulCancel(mul(c,y),p,p,via(mul(mul(p,c),y),'ring',mul(x,y),congr(j,mul(j,y),mul(p,c),x),'hyp'),nonzero(p,weaken(1,p,bound(p)))),have(eq(y,p),nonunitDvd(p,y,'hyp',witness(c,via(mul(c,y),'ring','hyp')),'hyp'),both(mulCancel(x,p,p,via(mul(x,y),congr(j,mul(x,j),p,y,sym()),'hyp'),nonzero(p,weaken(1,p,bound(p)))),'hyp'))))
lemma('scope_prime_power_mul_sq_left',[p,x,y],[Pr(p),neg(eq(x,1)),neg(eq(y,1)),mulEq,dvd(p,x)],and(eq(x,p),eq(y,p)),pDivXCase)
const pInProd=witness(p,sym())
const splitProd=forward(dvd(p,mul(x,y)),either(dvd(p,x),dvd(p,y)),apply('nat_prime_dvd_mul',[p,x,y]),pInProd)
const pDivY=mp(neg(dvd(p,x)),splitProd)
const pDivYClaim=unpack([eq(y,p),eq(x,p)],apply('scope_prime_power_mul_sq_left',[p,y,x],['hyp','hyp','hyp',via(mul(x,y),'ring','hyp'),pDivY]),both('hyp','hyp'))
lemma('scope_prime_power_mul_sq',[p,x,y],[Pr(p),neg(eq(x,1)),neg(eq(y,1)),mulEq],and(eq(x,p),eq(y,p)),cases(and(eq(x,p),eq(y,p)),dvd(p,x),apply('scope_prime_power_mul_sq_left',[p,x,y]),pDivYClaim))
const prodPowSq=all(z,imp(P(p,2,z),eq(mul(x,y),z)))
const fromPower=apply('scope_prime_power_mul_sq',[p,x,y],['hyp','hyp','hyp',invoke([j],[P(p,2,j)],eq(mul(x,y),j),[sq],[use('power_at_two',p)])])
const toPower=gen(z,intro(via(mul(p,y),congr(j,mul(j,y),x,p,left(eq(y,p))),sq,congr(j,mul(p,j),y,p,right(eq(x,p))),sym(samePower(p,2,z,sq,'hyp',use('power_at_two',p))))))
lemma('scope_prime_power_mul_sq_iff',[x,y,p],[Pr(p),neg(eq(x,1)),neg(eq(y,1))],iff(prodPowSq,and(eq(x,p),eq(y,p))),both(intro(fromPower),intro(toPower)))
import {valuation as V,valAt} from '../../survey/nat-valuation-more/valuation-helpers-next.mjs'
const [M,N,K,L,E,FV,G]=vars('sumM sumN sumK sumL sumE sumF sumG')
const sumExponent=add(add(K,L),1),prodInput=mul(M,N),leftSucc=powDiv(p,M,add(K,1)),rightSucc=powDiv(p,N,add(L,1))
const lowAt=(n,k)=>valAt(p,n,e=>le(k,e))
const zeroPowDiv=(n,k)=>gen(x,intro(change(t=>dvd(x,t),0,n,sym(),witness(0,'ring'))))
const leftZero=intro(absurd(mp(leftSucc,'hyp',zeroPowDiv(M,add(K,1)))))
const rightZero=intro(zeroPowDiv(N,add(L,1)))
const lowerFromDvd=(n,k,e,nz='hyp')=>invoke([j],[V(p,n,j)],le(k,j),[e],['hyp'],forward(powDiv(p,n,k),lowAt(n,k),apply('scope_valuation_pow_dvd_iff_big',[p,k,n],[bound(p),nz])))
const valLowFrom=(n,k,e,d)=>{const u=v('lowResult');return gen(u,intro(change(t=>le(k,t),e,u,apply('scope_valuation_val_unique',[p,n,e,u]),d)))}
const eLeK=notLt(K,E,intro(mp(leftSucc,'hyp',reverse(leftSucc,lowAt(M,add(K,1)),apply('scope_valuation_pow_dvd_iff_big',[p,add(K,1),M],[bound(p),'hyp']),valLowFrom(M,add(K,1),E,change(t=>le(t,E),s(K),add(K,1),'ring','hyp'))))))
const prodNz=nonzero(prodInput,posMul(M,N,pos(M),pos(N)))
import {posMul} from '../../tools/order.mjs'
const sumLow=lowerFromDvd(prodInput,sumExponent,G,prodNz)
const gEq=invoke([j,k,l],[V(p,prodInput,j),V(p,M,k),V(p,N,l)],eq(j,add(k,l)),[G,E,FV],['hyp','hyp','hyp'],apply('scope_valuation_val_mul_prime',[p,M,N]))
const fLeL=unsucc(FV,L,change(t=>lt(FV,t),add(L,1),s(L),'ring',notLe(add(L,1),FV)))
const gLeSum=change(t=>le(t,add(K,L)),add(E,FV),G,sym(gEq),plus(E,K,FV,L,eLeK,fLeL))
const fLower=['dne',intro(conflict(add(K,L),G,change(t=>le(t,G),sumExponent,s(add(K,L)),'ring',sumLow),gLeSum))]
const nonzeroCase=intro(obtain(E,V(p,M,E),use('scope_valuation_val_total',p,M),obtain(FV,V(p,N,FV),use('scope_valuation_val_total',p,N),obtain(G,V(p,prodInput,G),use('scope_valuation_val_total',p,prodInput),reverse(rightSucc,lowAt(N,add(L,1)),apply('scope_valuation_pow_dvd_iff_big',[p,add(L,1),N],[bound(p),'hyp']),valLowFrom(N,add(L,1),FV,fLower))))))
lemma('scope_prime_power_succ_or',[p,M,N,K,L],[Pr(p),powDiv(p,M,K),powDiv(p,N,L),powDiv(p,prodInput,sumExponent)],either(leftSucc,rightSucc),cases(either(leftSucc,rightSucc),eq(M,0),leftZero,cases(either(leftSucc,rightSucc),eq(N,0),rightZero,nonzeroCase)))
export const helpers=[...prior,...[...entries].filter(([id])=>id.startsWith('scope_prime_power_')).map(([id,r])=>[id,r.formula,r.script])]

