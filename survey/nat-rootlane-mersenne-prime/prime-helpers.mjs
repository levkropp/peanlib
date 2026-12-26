import {helpers as earlier} from '../../survey/nat-power-difference/helpers-div-power.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr,gap} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {power as P,sub as S} from '../../tools/graphs.mjs'
import {prime as Pr,divides as DVD,either} from '../../tools/sequence.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {nextPower,zeroPower,onePower,stepPower,monoPow,sumPower,powerValue,setPower,peelPower} from '../../tools/power.mjs'
import {powPos} from '../../tools/fact.mjs'
import {pos,forward,reverse,addCan,factor} from '../../tools/divisibility.mjs'
import {subEq,subZero} from '../../tools/truncated.mjs'
const [a,n,p,z,d,e,u,w,i,j,k,t,h,f,g]=vars('prBase prExp prPower prMinus prD prE prU prW prI prJ prK prT prH prF prG')
const prime0=(e)=>mp(Pr(0),use('nat_not_prime_zero'),change(t=>Pr(t),z,0,e,'hyp'))
const nz=intro(prime0(subZero(p,1,z,fromEq(p,1,zeroPower(a,p,setPower(a,n,0,p,'hyp','hyp'))),'hyp')))
const nGe2=strict(1,n,pos(n,nz),intro(mp(eq(n,1),'hyp',sym())))
const p0at=k=>apply('power_zero_base',[k,p],[setPower(0,n,s(k),p,'hyp',change(t=>P(t,n,p),a,0,'hyp','hyp'))])
const aNz=intro(obtain(k,eq(n,s(k)),posPred(n,pos(n,nz)),prime0(subZero(p,1,z,trans(p,0,1,fromEq(p,0,p0at(k)),zero(1)),'hyp'))))
const aOne=intro(prime0(subZero(p,1,z,fromEq(p,1,samePower(1,n,p,1,change(t=>P(t,n,p),a,1,'hyp','hyp'),use('power_one_base',n))),'hyp')))
const aGe2=strict(1,a,pos(a,aNz),intro(mp(eq(a,1),aOne,sym())))
const aPos=weaken(1,a,aGe2),pPos=powPos(a,n,p,aPos,'hyp')
const dvdBase=apply('scope_sub_one_dvd_pow_sub_one',[a,n,e,p,z],['hyp','hyp','hyp'])
const divEither=(v,z,h)=>invoke([j],[DVD(j,z)],either(eq(j,1),eq(j,z)),[v],[h],apply('nat_prime_eq_one_or_self_of_dvd',[z],['hyp']))
const aEqBranch=via(add(1,e),sym(subEq(a,1,e,aPos,'hyp')),add(1,1),congr(t,add(1,t),e,1,'hyp'),'ring')
const eEq=mp(neg(eq(e,1)),divEither(e,z,dvdBase),'hyp')
const aEqP=via(add(1,e),sym(subEq(a,1,e,aPos,'hyp')),add(1,z),congr(t,add(1,t),e,z,eEq),subEq(p,1,z,pPos,'hyp'))
const aLtP=apply('power_strict_exponent',[a,1,n,a,p],[aGe2,nGe2,onePower(a),'hyp'])
const aEq2=obtain(e,S(a,1,e),use('sub_total',a,1),cases(eq(a,2),eq(e,1),aEqBranch,absurd(mp(eq(a,p),ne(a,p,aLtP),aEqP))))
const dNz=intro(mp(eq(n,0),nz,apply('dvd_zero_left',[n],[change(t=>DVD(t,n),d,0,'hyp','hyp')])))
const dGe2=strict(1,d,pos(d,dNz),intro(mp(eq(d,1),'hyp',sym())))
const uPos=powPos(a,d,u,aPos,'hyp')
const aLtU=apply('power_strict_exponent',[a,1,d,a,u],[aGe2,dGe2,onePower(a),'hyp'])
const uEq2=via(add(1,w),sym(subEq(u,1,w,uPos,'hyp')),add(1,1),congr(t,add(1,t),w,1,'hyp'),'ring')
const wNe1=intro(conflict(2,u,leLt(2,a,u,aGe2,aLtU),fromEq(u,2,uEq2)))
const dvdU=invoke([i,j,k,h],[P(a,d,i),S(i,1,j),P(a,n,k),S(k,1,h)],DVD(j,h),[u,w,p,z],['hyp','hyp','hyp','hyp'],apply('scope_pow_sub_one_dvd_pow_sub_one',[d,n,a],['hyp']))
const wEqZ=mp(neg(eq(w,1)),divEither(w,z,dvdU),wNe1)
const uEqP=via(add(1,w),sym(subEq(u,1,w,uPos,'hyp')),add(1,z),congr(t,add(1,t),w,z,wEqZ),subEq(p,1,z,pPos,'hyp'))
const dEqN=apply('scope_power_inj_exponent',[a,d,n,u,p],[aGe2,'hyp','hyp',uEqP])
const primeN=both(nGe2,gen(d,intros(2,readPower(a,d,u,obtain(w,S(u,1,w),use('sub_total',u,1),dEqN)))))
lemma('scope_prime_power_sub_one',[a,n,p,z],[neg(eq(n,1)),P(a,n,p),S(p,1,z),Pr(z)],and(eq(a,2),Pr(n)),both(aEq2,primeN))
const pEq2=samePower(2,1,p,2,setPower(2,n,1,p,'hyp','hyp'),onePower(2))
const zEq1=addCan(z,1,1,via(p,subEq(p,1,z,fromEq(p,2,pEq2),'hyp'),2,pEq2,'ring'))
// p≥1 from p=2, needed in subtraction.
const zEq1Fixed=addCan(z,1,1,via(p,subEq(p,1,z,convert(1,p,1,2,use('le_succ',1),'ring',sym(pEq2)),'hyp'),2,pEq2,'ring'))
const nNe1=intro(mp(Pr(1),use('nat_not_prime_one'),change(t=>Pr(t),z,1,zEq1Fixed,'hyp')))
lemma('scope_mersenne_prime_exp',[n,p,z],[P(2,n,p),S(p,1,z),Pr(z)],Pr(n),right(eq(2,2),apply('scope_prime_power_sub_one',[2,n,p,z],[nNe1,'hyp','hyp','hyp'])))
const F=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))}
lemma('scope_mersenne_prime_bundle',[],[],conj(F('power_total'),F('scope_prime_power_sub_one'),F('scope_mersenne_prime_exp')),both(use('power_total'),both(use('scope_prime_power_sub_one'),use('scope_mersenne_prime_exp'))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_')).map(([id,r])=>[id,r.formula,r.script])
