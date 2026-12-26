import '../../../tools/proofs.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,all,every,ex,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,absurd} from '../../../tools/calculus.mjs';import {refl,weaken,zero,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,unsucc,trans,eqLE,ltLe,timesLt,notLe,leLt} from '../../../tools/order.mjs';import {entry as E,divides as dvd,prime as Pr,either} from '../../../tools/sequence.mjs';import {forward,reverse,iff,dvdLE,pos,factor} from '../../../tools/divisibility.mjs';import {primeNz,primeNu,nonzero,bound as primeBound} from '../../../tools/prime.mjs';import {selfDvd,dividesThrough} from '../../../tools/euclid.mjs';import {factorLeft,factorRight,mulDivides} from '../../../tools/scaling.mjs';import {withPrime,strongInduction} from '../../../tools/prime-divisors.mjs';import {choose as Ch} from '../../../tools/graphs.mjs';const [x,q,p,k,d,z,t,a,b,L,A,i,j,u,y,X,Y,P,Q,tt,n,T,m,S,C]=vars('bcX bcQ bcP bcK bcD bcZ bcT bcA bcB bcLength bcEnd bcI bcJ bcU bcY bcXX bcYY bcPP bcQQ bcTT bcN bcTarget bcM bcSuffix bcChoose');const sf=x=>{let p=v('prime');return all(p,imp(Pr(p),neg(dvd(mul(p,p),x))))};const sfUse=(x,p,h='hyp')=>{const w=v('sfPrime');return invoke([w],[Pr(w)],neg(dvd(mul(w,w),x)),[p],['hyp'],h)};const dPrime=(p,q,proof)=>forward(dvd(p,q),eq(p,q),apply('nat_prime_dvd_prime_iff_eq',[p,q]),proof);const dOr=(d,x,y,h)=>forward(dvd(d,mul(x,y)),either(dvd(d,x),dvd(d,y)),apply('nat_prime_dvd_mul',[d,x,y]),h);const pIn=(p,x,y,h,not)=>cases(dvd(p,x),dvd(p,x),'hyp',absurd(mp(dvd(p,y),not,mp(neg(dvd(p,x)),dOr(p,x,y,h)))));
{
const ruleFor=x=>every([P],impl(Pr(P),dvd(P,x),dvd(P,T)));
const prop=x=>impl(lt(0,x),sf(x),ruleFor(x),dvd(x,T));
const proveStep=(x,ih)=>{
const qNz=intro(mp(eq(x,0),nonzero(x,'hyp'),via(mul(p,q),sym(),mul(p,0),congr(t,mul(p,t),q,0),'ring')));
const qPos=pos(q,qNz);
const qLess=change(t=>lt(q,t),mul(p,q),x,'hyp',change(t=>lt(t,mul(p,q)),mul(1,q),q,'ring',timesLt(1,p,q,q,primeBound(p),qPos,refl(q))));
const qDvdX=change(t=>dvd(q,t),mul(p,q),x,'hyp',factorRight(p,q));
const qSf=gen(P,intros(2,mp(dvd(mul(P,P),x),sfUse(x,P),dividesThrough(mul(P,P),q,x,'hyp',qDvdX))));
const qRule=gen(P,intros(2,invoke([Q],[Pr(Q),dvd(Q,x)],dvd(Q,T),[P],['hyp',dividesThrough(P,q,x,'hyp',qDvdX)])));
const qDvdT=mp(ruleFor(q),mp(sf(q),mp(lt(0,q),ih(q,qLess),qPos),qSf),qRule);
const pDvdT=invoke([P],[Pr(P),dvd(P,x)],dvd(P,T),[p],['hyp','hyp']);
const pNotQ=intro(mp(dvd(mul(p,p),x),sfUse(x,p),factor(p,q,t,witness(t,via(mul(p,mul(p,t)),'ring',mul(p,q),congr(z,mul(p,z),mul(p,t),q),'hyp')))));
const pDvdK=pIn(p,k,q,change(t=>dvd(p,t),T,mul(k,q),via(mul(q,k),sym(),'ring'),pDvdT),pNotQ);
const finalWitness=witness(z,via(mul(mul(p,q),z),congr(t,mul(t,z),x,mul(p,q),sym()),mul(q,mul(p,z)),'ring',mul(q,k),congr(t,mul(q,t),mul(p,z),k),'hyp'));
const composite=withPrime(x,p,factor(p,x,q,factor(q,T,k,factor(p,k,z,finalWitness,pDvdK),qDvdT)),'hyp');
return intros(3,cases(dvd(x,T),eq(x,1),change(t=>dvd(t,T),1,x,sym(),use('one_divides',T)),composite));
};
lemma('scope_primorial_sf_cover',[T],[],all(x,prop(x)),strongInduction(prop,proveStep));
}



