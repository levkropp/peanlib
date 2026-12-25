import {helpers as prior} from './prime-power-helpers.mjs'
import {factorization as V,readFactor as readV} from '../nat-factorization11/factorization-helpers.mjs'
import {minFac as M} from '../nat-minfac12/minfac-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,cancel,prev} from '../../tools/order.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {reverse,forward,pos,iff,dvdLE} from '../../tools/divisibility.mjs'
import {bound,nonzero,primeNu} from '../../tools/prime.mjs'
import {power as P,log as L,coprime as Cp,quotient as Q} from '../../tools/graphs.mjs'
import {onePower,zeroPower,nextPower} from '../../tools/power.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {readQ} from '../../tools/log-division.mjs'
import {readLog} from '../../tools/logarithm.mjs'
const [p,k,n,m,e,q,x,y,z,j,a,b,t,u,r]=vars('ippP ippK ippN ippM ippE ippQ ippX ippY ippZ ippJ ippA ippB ippT ippU ippR')
export const BPP=n=>{const [p,k]=vars('baseWitness exponentWitness');return ex(p,and(le(p,n),ex(k,conj(le(k,n),Pr(p),lt(0,k),P(p,k,n)))))}
const openPP=(n,body)=>obtain(p,and(le(p,n),ex(k,conj(le(k,n),Pr(p),lt(0,k),P(p,k,n)))),'hyp',unpack([le(p,n),ex(k,conj(le(k,n),Pr(p),lt(0,k),P(p,k,n)))],'hyp',obtain(k,conj(le(k,n),Pr(p),lt(0,k),P(p,k,n)),'hyp',unpack([le(k,n),Pr(p),lt(0,k),P(p,k,n)],'hyp',body))))
const mulBound=invoke([j,x],[P(p,j,x)],le(mul(p,j),x),[k,n],['hyp'],apply('nat_mul_le_pow',[p],[primeNu(p)]))
const baseBound=trans(p,mul(p,k),n,convert(p,mul(p,k),mul(p,1),mul(p,k),times(p,p,1,k,refl(p),'hyp')),mulBound)
const expBound=trans(k,mul(p,k),n,convert(k,mul(p,k),mul(1,k),mul(p,k),times(1,p,k,k,weaken(1,p,bound(p)),refl(k))),mulBound)
lemma('scope_ipp_bounds',[p,k,n],[Pr(p),lt(0,k),P(p,k,n)],and(le(p,n),le(k,n)),both(baseBound,expBound))
lemma('scope_ipp_intro',[p,k,n],[Pr(p),lt(0,k),P(p,k,n)],BPP(n),witness(p,both(baseBound,witness(k,both(expBound,both('hyp',both('hyp','hyp')))))))
lemma('scope_ipp_prime',[n],[Pr(n)],BPP(n),apply('scope_ipp_intro',[n,1,n],['hyp',posSucc(0),onePower(n)]))
lemma('scope_ipp_two_le',[n],[BPP(n)],le(2,n),openPP(n,trans(2,p,n,bound(p),'hyp')))
lemma('scope_ipp_pos',[n],[BPP(n)],lt(0,n),leLt(0,1,n,zero(1),apply('scope_ipp_two_le',[n])))
const logBound=readPower(2,k,x,apply('le_log_at_pow',[2,n,z,k,x],[refl(2),'hyp','hyp',invoke([t,j],[P(2,k,t),P(p,k,j)],le(t,j),[x,n],['hyp','hyp'],invoke([j],[],every([t,u],impl(P(2,j,t),P(p,j,u),le(t,u))),[k],[],apply('power_mono_base',[2,p],[bound(p)])))]))
lemma('scope_ipp_log_bound',[p,k,n,z],[Pr(p),P(p,k,n),L(2,n,z)],le(k,z),logBound)
const mEq=invoke([u,q],[P(p,k,u),M(u,q)],eq(q,p),[n,m],['hyp','hyp'],apply('scope_minfac_prime_pow',[p,k],['hyp',nonzero(k,'hyp')]))
const eEq=invoke([u,j],[P(p,k,u),V(u,p,j)],eq(j,k),[n,e],['hyp',change(t=>V(n,t,e),m,p,mEq,'hyp')],apply('scope_factorization_prime_pow_self',[p,k]))
const powMatch=samePower(m,e,x,n,'hyp',change(t=>P(t,e,n),p,m,sym(mEq),change(t=>P(p,t,n),k,e,sym(eEq),'hyp')))
lemma('scope_ipp_minfac_pow_factorization',[n],[BPP(n)],every([m,e,x],impl(M(n,m),V(n,m,e),P(m,e,x),eq(x,n))),gens([m,e,x],intros(3,openPP(n,powMatch))))
const mPr=invoke([j],[M(n,j)],Pr(j),[m],['hyp'],apply('scope_minfac_prime',[n]))
const ePos=pos(e,intro(mp(eq(n,1),'hyp',zeroPower(m,n,change(t=>P(m,t,n),e,0,'hyp','hyp')))))
lemma('scope_ipp_from_minfac_pow',[n,m,e],[neg(eq(n,1)),M(n,m),P(m,e,n)],BPP(n),apply('scope_ipp_intro',[m,e,n],[mPr,ePos,'hyp']))
const divPow=(p,m,k)=>{const z=v('powerOut');return all(z,imp(P(p,k,z),dvd(m,z)))}
const powRep=(p,m,k)=>{const z=v('powerOut');return all(z,imp(P(p,k,z),eq(m,z)))}
const expW=(p,m,k)=>{const j=v('exponent');return ex(j,and(le(j,k),powRep(p,m,j)))}
const allDiv=gen(z,intro(change(t=>dvd(m,t),n,z,samePower(p,k,n,z,'hyp','hyp'),'hyp')))
const getRep=forward(divPow(p,m,k),expW(p,m,k),apply('scope_prime_power_divisor_iff',[p,k,m]),allDiv)
const mPow=change(t=>P(p,j,t),x,m,sym(invoke([u],[P(p,j,u)],eq(m,u),[x])),'hyp')
const jPos=pos(j,intro(mp(eq(m,1),'hyp',zeroPower(p,m,change(t=>P(p,t,m),j,0,'hyp',mPow)))))
const divProof=obtain(j,and(le(j,k),powRep(p,m,j)),getRep,unpack([le(j,k),powRep(p,m,j)],'hyp',readPower(p,j,x,apply('scope_ipp_intro',[p,j,m],['hyp',jPos,mPow]))))
lemma('scope_ipp_dvd',[n,m],[BPP(n),dvd(m,n),neg(eq(m,1))],BPP(m),openPP(n,divProof))






const powEq=(p,k,n,rev=false)=>{const x=v('powerEq');return all(x,imp(P(p,k,x),rev?eq(n,x):eq(x,n)))}
const toPowEq=(p,k,n,rev=false)=>gen(x,intro(rev?samePower(p,k,n,x,'hyp','hyp'):samePower(p,k,x,n,'hyp','hyp')))
const fromPowEq=(p,k,n,rev=false,body)=>readPower(p,k,x,have(P(p,k,n),change(t=>P(p,k,t),x,n,rev?sym(invoke([u],[P(p,k,u)],eq(n,u),[x])):invoke([u],[P(p,k,u)],eq(u,n),[x]),'hyp'),body))
const repU=n=>{const [p,k]=vars('reprBase reprExp');return ex(p,ex(k,conj(Pr(p),lt(0,k),powEq(p,k,n))))}
const repB=n=>{const [p,k]=vars('reprBase reprExp');return ex(p,and(le(p,n),ex(k,conj(le(k,n),Pr(p),lt(0,k),powEq(p,k,n)))))}
const logLe=(n,k)=>{const t=v('reprLog');return all(t,imp(L(2,n,t),le(k,t)))}
const repLog=n=>{const [p,k]=vars('reprBase reprExp');return ex(k,conj(logLe(n,k),lt(0,k),ex(p,conj(le(p,n),powEq(p,k,n,true),Pr(p)))))}
const introPP=(p,k,n)=>apply('scope_ipp_intro',[p,k,n])
lemma('scope_ipp_one_lt',[n],[BPP(n)],lt(1,n),apply('scope_ipp_two_le',[n]))
lemma('scope_ipp_unbounded_iff',[n],[],iff(BPP(n),repU(n)),both(intro(openPP(n,witness(p,witness(k,both('hyp',both('hyp',toPowEq(p,k,n))))))),intro(obtain(p,ex(k,conj(Pr(p),lt(0,k),powEq(p,k,n))),'hyp',obtain(k,conj(Pr(p),lt(0,k),powEq(p,k,n)),'hyp',unpack([Pr(p),lt(0,k),powEq(p,k,n)],'hyp',fromPowEq(p,k,n,false,introPP(p,k,n))))))))
lemma('scope_ipp_bounded_iff',[n],[],iff(BPP(n),repB(n)),both(intro(openPP(n,witness(p,both('hyp',witness(k,both('hyp',both('hyp',both('hyp',toPowEq(p,k,n))))))))),intro(obtain(p,and(le(p,n),ex(k,conj(le(k,n),Pr(p),lt(0,k),powEq(p,k,n)))),'hyp',unpack([le(p,n),ex(k,conj(le(k,n),Pr(p),lt(0,k),powEq(p,k,n)))],'hyp',obtain(k,conj(le(k,n),Pr(p),lt(0,k),powEq(p,k,n)),'hyp',unpack([le(k,n),Pr(p),lt(0,k),powEq(p,k,n)],'hyp',fromPowEq(p,k,n,false,introPP(p,k,n)))))))))
const logPart=gen(t,intro(apply('scope_ipp_log_bound',[p,k,n,t])))
const logFromPP=openPP(n,witness(k,both(logPart,both('hyp',witness(p,both('hyp',both(toPowEq(p,k,n,true),'hyp')))))))
const innerLog=conj(le(p,n),powEq(p,k,n,true),Pr(p))
const outerLog=conj(logLe(n,k),lt(0,k),ex(p,innerLog))
const logToPP=obtain(k,outerLog,'hyp',unpack([logLe(n,k),lt(0,k),ex(p,innerLog)],'hyp',obtain(p,innerLog,'hyp',unpack([le(p,n),powEq(p,k,n,true),Pr(p)],'hyp',fromPowEq(p,k,n,true,introPP(p,k,n))))))
lemma('scope_ipp_log_iff',[n],[],iff(BPP(n),repLog(n)),both(intro(logFromPP),intro(logToPP)))
const minFacEq=n=>{const [m,e,x]=vars('reprMin reprVal reprPow');return every([m,e,x],impl(M(n,m),V(n,m,e),P(m,e,x),eq(x,n)))}
const getMinFac=body=>obtain(m,M(n,m),use('scope_minfac_total',n),body)
const getFactor=body=>obtain(e,V(n,m,e),use('scope_factorization_total',n,m),body)

const powMinEq=invoke([q,j,t],[M(n,q),V(n,q,j),P(q,j,t)],eq(t,n),[m,e,x])
const fromMinFac=getMinFac(getFactor(readPower(m,e,x,apply('scope_ipp_from_minfac_pow',[n,m,e],['hyp','hyp',change(t=>P(m,e,t),x,n,powMinEq,'hyp')]))))
lemma('scope_ipp_from_minfac_pow_factorization',[n],[minFacEq(n),neg(eq(n,1))],BPP(n),fromMinFac)
lemma('scope_ipp_minfac_pow_factorization_iff',[n],[neg(eq(n,1))],iff(BPP(n),minFacEq(n)),both(intro(apply('scope_ipp_minfac_pow_factorization',[n])),intro(apply('scope_ipp_from_minfac_pow_factorization',[n]))))




const minFacEqDup=n=>{const [m,q,e,x]=vars('reprMin reprMinDup reprVal reprPow');return every([m,q,e,x],impl(M(n,m),M(n,q),V(n,q,e),P(m,e,x),eq(x,n)))}
const minAtDup=invoke([u,t,a],[M(n,u),V(n,u,t),P(u,t,a)],eq(a,n),[m,e,x],['hyp',change(t=>V(n,t,e),q,m,apply('scope_minfac_unique',[n,q,m]),'hyp'),'hyp'],apply('scope_ipp_minfac_pow_factorization',[n]))
lemma('scope_ipp_minfac_pow_factorization_dup',[n],[BPP(n)],every([m,q,e,x],impl(M(n,m),M(n,q),V(n,q,e),P(m,e,x),eq(x,n))),gens([m,q,e,x],intros(4,minAtDup)))
const dupEq=invoke([u,t,a,b],[M(n,u),M(n,t),V(n,t,a),P(u,a,b)],eq(b,n),[m,m,e,x])
const fromDup=getMinFac(getFactor(readPower(m,e,x,apply('scope_ipp_from_minfac_pow',[n,m,e],['hyp','hyp',change(t=>P(m,e,t),x,n,dupEq,'hyp')]))))
lemma('scope_ipp_from_minfac_pow_factorization_dup',[n],[minFacEqDup(n),neg(eq(n,1))],BPP(n),fromDup)
lemma('scope_ipp_minfac_pow_factorization_iff_dup',[n],[neg(eq(n,1))],iff(BPP(n),minFacEqDup(n)),both(intro(apply('scope_ipp_minfac_pow_factorization_dup',[n])),intro(apply('scope_ipp_from_minfac_pow_factorization_dup',[n]))))
const minPowerEq=(n,k)=>{const [m,x]=vars('reprMin reprPow');return every([m,x],impl(M(n,m),P(m,k,x),eq(n,x)))}
const repMinLog=n=>{const k=v('reprExp');return ex(k,conj(logLe(n,k),lt(0,k),minPowerEq(n,k)))}
const minLogEq=gens([m,x],intros(2,samePower(m,k,n,x,change(t=>P(t,k,n),p,m,sym(mEq),'hyp'),'hyp')))
const minLogFrom=openPP(n,witness(k,both(logPart,both('hyp',minLogEq))))



const minLogNnotOne=intro(readLog(2,n,z,conflict(0,k,'hyp',change(t=>le(k,t),z,0,apply('log_unique',[2,n,z,0],['hyp',change(t=>L(2,t,0),1,n,sym(),apply('log_below_base',[2,1],[refl(2)]))]),invoke([u],[L(2,n,u)],le(k,u),[z])))))
const minRepBack=obtain(k,conj(logLe(n,k),lt(0,k),minPowerEq(n,k)),'hyp',unpack([logLe(n,k),lt(0,k),minPowerEq(n,k)],'hyp',getMinFac(readPower(m,k,x,apply('scope_ipp_intro',[m,k,n],[invoke([j],[M(n,j)],Pr(j),[m],['hyp'],apply('scope_minfac_prime',[n],[minLogNnotOne])),'hyp',change(t=>P(m,k,t),x,n,sym(invoke([q,u],[M(n,q),P(q,k,u)],eq(n,u),[m,x])),'hyp')])))))
lemma('scope_ipp_minfac_log_iff',[n],[],iff(BPP(n),repMinLog(n)),both(intro(minLogFrom),intro(minRepBack)))
const openPP2=(n,body)=>obtain(p,and(le(p,n),ex(j,conj(le(j,n),Pr(p),lt(0,j),P(p,j,n)))),'hyp',unpack([le(p,n),ex(j,conj(le(j,n),Pr(p),lt(0,j),P(p,j,n)))],'hyp',obtain(j,conj(le(j,n),Pr(p),lt(0,j),P(p,j,n)),'hyp',unpack([le(j,n),Pr(p),lt(0,j),P(p,j,n)],'hyp',body))))
const ppPow=(n,k)=>{const x=v('result');return all(x,imp(P(n,k,x),BPP(x)))}
const ppPowerBoth=invoke([u,t],[P(n,u,t)],P(p,mul(j,u),t),[k,x],['hyp'],apply('power_mul_exponents',[p,j,n]))
const powFromPP=gen(x,intro(openPP2(n,apply('scope_ipp_intro',[p,mul(j,k),x],['hyp',apply('rp_mul_pos',[j,k],['hyp',pos(k)]),ppPowerBoth]))))
const powNdiv=apply('power_dvd_of_le',[n,1,k,n,x],[pos(k),onePower(n),'hyp'])
const powNnotOne=intro(conflict(1,x,apply('scope_ipp_one_lt',[x]),fromEq(x,1,samePower(1,k,x,1,change(t=>P(t,k,x),n,1,'hyp','hyp'),invoke([u],[],P(1,u,1),[k],[],use('power_one_base'))))))
const powToPP=readPower(n,k,x,have(BPP(x),invoke([u],[P(n,k,u)],BPP(u),[x]),apply('scope_ipp_dvd',[x,n],['hyp',powNdiv,powNnotOne])))
lemma('scope_ipp_pow_iff',[n,k],[neg(eq(k,0))],iff(ppPow(n,k),BPP(n)),both(intro(powToPP),intro(powFromPP)))



import {withPrime} from '../../tools/prime-divisors.mjs'
import {dividesThrough,selfDvd,dvdZero} from '../../tools/euclid.mjs'
import {mulDivides,dividesMul} from '../../tools/scaling.mjs'
const qDvdP=invoke([t,u],[P(p,t,u),dvd(q,u)],dvd(q,p),[k,n],['hyp',dividesThrough(q,m,n,'hyp','hyp')],apply('scope_minfac_prime_dvd_pow',[q,p]))
const qEq=forward(dvd(q,p),eq(q,p),apply('nat_prime_dvd_prime_iff_eq',[q,p]),qDvdP)
const pDvdA=change(t=>dvd(t,a),q,p,qEq,dividesThrough(q,m,a,'hyp','hyp'))
const noCommon=mp(dvd(p,a),'hyp',pDvdA)
const coprimeProof=gen(m,intros(2,['dne',intro(withPrime(m,q,noCommon,'hyp'))]))
lemma('scope_ipp_power_coprime_of_no_dvd',[p,k,n,a],[Pr(p),P(p,k,n),neg(dvd(p,a))],Cp(n,a),coprimeProof)
const notBoth=intro(mp(eq(p,1),primeNu(p),invoke([u],[dvd(u,a),dvd(u,b)],eq(u,1),[p])))
const leftCancel=forward(dvd(n,mul(a,b)),dvd(n,a),apply('nat_coprime_dvd_mul_right',[a,b,n],[apply('scope_ipp_power_coprime_of_no_dvd',[p,k,n,b],['hyp','hyp',notBoth])]))
const rightCancel=forward(dvd(n,mul(a,b)),dvd(n,b),apply('nat_coprime_dvd_mul_left',[a,b,n],[apply('scope_ipp_power_coprime_of_no_dvd',[p,k,n,a])]))


const fwd=cases(either(dvd(n,a),dvd(n,b)),dvd(p,a),intro(absurd(mp(dvd(n,a),'hyp',leftCancel))),intro(rightCancel))
const back=cases(dvd(n,mul(a,b)),dvd(n,a),mulDivides(n,a,b),dividesMul(n,a,b,mp(neg(dvd(n,a)),'hyp','hyp')))
lemma('scope_ipp_coprime_mul',[n,a,b],[Cp(a,b),BPP(n)],iff(dvd(n,mul(a,b)),either(dvd(n,a),dvd(n,b))),both(intro(openPP(n,fwd)),intro(back)))



const ordComplOne=(n,p)=>{const [e,x,q]=vars('ordExp ordPower ordQuot');return every([e,x,q],impl(V(n,p,e),P(p,e,x),Q(n,x,q),eq(q,1)))}
const ordComplExist=n=>{const p=v('ordPrime');return ex(p,and(Pr(p),ordComplOne(n,p)))}
const ordEqOne=invoke([a,b,t,u],[P(p,k,a),V(a,p,b),P(p,b,t),Q(a,t,u)],eq(u,1),[n,e,x,q],['hyp','hyp','hyp','hyp'],apply('scope_factorization_ordcompl_self_pow',[p,k]))
lemma('scope_ipp_exists_ordcompl_one',[n],[BPP(n)],ordComplExist(n),openPP(n,witness(p,both('hyp',gens([e,x,q],intros(3,ordEqOne))))))
const prod=invoke([t,u,j],[V(n,p,t),P(p,t,u),Q(n,u,j)],eq(mul(u,j),n),[e,x,q],['hyp','hyp','hyp'],use('scope_factorization_quotient_product',n,p))
const xEq=via(mul(x,q),rw(q,1,'hyp'),prod)
const powKnown=change(t=>P(p,e,t),x,n,xEq,'hyp')
const ePositive=pos(e,intro(mp(eq(n,1),'hyp',zeroPower(p,n,change(t=>P(p,t,n),e,0,'hyp',powKnown)))))
const ordBack=readV(n,p,e,readPower(p,e,x,readQ(n,x,q,have(eq(q,1),invoke([t,u,j],[V(n,p,t),P(p,t,u),Q(n,u,j)],eq(j,1),[e,x,q]),apply('scope_ipp_intro',[p,e,n],['hyp',ePositive,powKnown])))))
lemma('scope_ipp_from_ordcompl_one',[n,p],[neg(eq(n,1)),Pr(p),ordComplOne(n,p)],BPP(n),ordBack)
lemma('scope_ipp_ordcompl_one_iff',[n],[neg(eq(n,1))],iff(BPP(n),ordComplExist(n)),both(intro(apply('scope_ipp_exists_ordcompl_one',[n])),intro(obtain(p,and(Pr(p),ordComplOne(n,p)),'hyp',unpack([Pr(p),ordComplOne(n,p)],'hyp',apply('scope_ipp_from_ordcompl_one',[n,p]))))))
const boundFromOrd=readV(n,p,e,readPower(p,e,x,readQ(n,x,q,have(eq(q,1),invoke([t,u,j],[V(n,p,t),P(p,t,u),Q(n,u,j)],eq(j,1),[e,x,q]),left(le(e,n),apply('scope_ipp_bounds',[p,e,n],['hyp',ePositive,powKnown]))))))
lemma('scope_ipp_ordcompl_bound',[n,p],[neg(eq(n,1)),Pr(p),ordComplOne(n,p)],le(p,n),boundFromOrd)



const primeDiv=(n,p)=>and(Pr(p),dvd(p,n))
const uniqueAt=(n,p)=>{const q=v('uniquePrime');return all(q,imp(primeDiv(n,q),eq(q,p)))}


const uniquePrime=n=>{const p=v('uniqueBase');return ex(p,and(primeDiv(n,p),uniqueAt(n,p)))}
const baseDvd=apply('power_dvd_of_le',[p,1,k,p,n],['hyp',onePower(p),'hyp'])
const otherDvd=invoke([j,u],[P(p,j,u),dvd(q,u)],dvd(q,p),[k,n],['hyp','hyp'],apply('scope_minfac_prime_dvd_pow',[q,p]))
const otherEq=forward(dvd(q,p),eq(q,p),apply('nat_prime_dvd_prime_iff_eq',[q,p]),otherDvd)
const uniqueForward=openPP(n,witness(p,both(both('hyp',baseDvd),gen(q,intro(unpack([Pr(q),dvd(q,n)],'hyp',otherEq))))))
const uniqueNnotOne=intro(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),change(t=>dvd(p,t),n,1,'hyp','hyp')))
const uniqueByZero=(r)=>invoke([u],[primeDiv(n,u)],eq(u,p),[r],[both(use(r===2?'nat_prime_two':'nat_prime_three'),change(t=>dvd(r,t),0,n,sym(),dvdZero(r)))])
const uniqueNnotZero=intro(mp(eq(2,3),ne(2,3,refl(3)),via(p,uniqueByZero(2),sym(uniqueByZero(3)))))
const qDivN=invoke([t,u,j],[V(n,p,t),P(p,t,u),Q(n,u,j)],dvd(j,n),[e,x,q],['hyp','hyp','hyp'],use('scope_factorization_ordcompl_dvd',n,p))
const qNoDiv=invoke([t,u,j],[V(n,p,t),P(p,t,u),Q(n,u,j)],neg(dvd(p,j)),[e,x,q],['hyp','hyp','hyp'],apply('scope_factorization_ordcompl_no_dvd',[n,p],['hyp',uniqueNnotZero]))
const aEqP=invoke([u],[primeDiv(n,u)],eq(u,p),[a],[both('hyp',dividesThrough(a,q,n,'hyp',qDivN))])
const ordOneByUnique=gens([e,x,q],intros(3,['dne',intro(withPrime(q,a,mp(dvd(p,q),qNoDiv,change(t=>dvd(t,q),a,p,aEqP,'hyp')),'hyp'))]))
const uniqueBackward=obtain(p,and(primeDiv(n,p),uniqueAt(n,p)),'hyp',unpack([primeDiv(n,p),uniqueAt(n,p)],'hyp',unpack([Pr(p),dvd(p,n)],'hyp',apply('scope_ipp_from_ordcompl_one',[n,p],[uniqueNnotOne,'hyp',ordOneByUnique]))))
lemma('scope_ipp_unique_prime_iff',[n],[],iff(BPP(n),uniquePrime(n)),both(intro(uniqueForward),intro(uniqueBackward)))
export const helpers=[...prior,...[...entries].filter(([id,r])=>id.startsWith('scope_ipp_')).map(([id,r])=>[id,r.formula,r.script])]

