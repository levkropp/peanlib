import './square-helpers.mjs';import './split-helpers.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,all,every,ex,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,absurd} from '../../tools/calculus.mjs';import {refl,weaken,zero,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,unsucc,trans,eqLE,ltLe,timesLt,notLe,leLt} from '../../tools/order.mjs';import {entry as E,divides as dvd,prime as Pr,either} from '../../tools/sequence.mjs';import {forward,reverse,iff,dvdLE,pos,factor} from '../../tools/divisibility.mjs';import {primeNz,primeNu,nonzero,bound as primeBound} from '../../tools/prime.mjs';import {selfDvd,dividesThrough} from '../../tools/euclid.mjs';import {factorLeft,factorRight,mulDivides} from '../../tools/scaling.mjs';import {withPrime,strongInduction} from '../../tools/prime-divisors.mjs';import {choose as Ch} from '../../tools/graphs.mjs';const [x,q,p,k,d,z,t,a,b,L,A,i,j,u,y,X,Y,P,Q,tt,n,T,m,S,C]=vars('bcX bcQ bcP bcK bcD bcZ bcT bcA bcB bcLength bcEnd bcI bcJ bcU bcY bcXX bcYY bcPP bcQQ bcTT bcN bcTarget bcM bcSuffix bcChoose');const sf=x=>{let p=v('prime');return all(p,imp(Pr(p),neg(dvd(mul(p,p),x))))};const sfUse=(x,p,h='hyp')=>{const w=v('sfPrime');return invoke([w],[Pr(w)],neg(dvd(mul(w,w),x)),[p],['hyp'],h)};const dPrime=(p,q,proof)=>forward(dvd(p,q),eq(p,q),apply('nat_prime_dvd_prime_iff_eq',[p,q]),proof);const dOr=(d,x,y,h)=>forward(dvd(d,mul(x,y)),either(dvd(d,x),dvd(d,y)),apply('nat_prime_dvd_mul',[d,x,y]),h);const pIn=(p,x,y,h,not)=>cases(dvd(p,x),dvd(p,x),'hyp',absurd(mp(dvd(p,y),not,mp(neg(dvd(p,x)),dOr(p,x,y,h)))));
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

{
const total=add(m,n),prim=T,base=A;const rule=(v,k)=>every([P],imp(Pr(P),iff(dvd(P,v),le(P,k))));const hs=[le(n,m),lt(0,prim),sf(prim),eq(mul(base,S),prim),rule(prim,total),rule(base,m),Ch(total,m,C)];const sfS=gen(P,intros(2,mp(dvd(mul(P,P),prim),sfUse(prim,P),dividesThrough(mul(P,P),S,prim,'hyp',change(t=>dvd(S,t),mul(base,S),prim,'hyp',factorRight(base,S))))));
const Spos=pos(S,intro(mp(eq(prim,0),nonzero(prim,'hyp'),via(mul(base,S),sym(),mul(base,0),congr(t,mul(base,t),S,0),'ring'))));
const pDvdP=dividesThrough(p,S,prim,'hyp',change(t=>dvd(S,t),mul(base,S),prim,'hyp',factorRight(base,S)));
const pLe=forward(dvd(p,prim),le(p,total),invoke([P],[Pr(P)],iff(dvd(P,prim),le(P,total)),[p],['hyp']),pDvdP);
const pBase=reverse(dvd(p,base),le(p,m),invoke([P],[Pr(P)],iff(dvd(P,base),le(P,m)),[p],['hyp']),'hyp');
const bothSquare=factor(p,base,k,factor(p,S,z,witness(mul(k,z),via(mul(mul(p,k),mul(p,z)),'ring',mul(base,mul(p,z)),congr(t,mul(t,mul(p,z)),mul(p,k),base),mul(base,S),congr(t,mul(base,t),mul(p,z),S),'hyp'))),pBase);
const mLt=notLe(p,m,intro(mp(dvd(mul(p,p),prim),sfUse(prim,p),bothSquare)));
const nLt=leLt(n,m,p,'hyp',mLt);
const pChoose=invoke([Q],[Ch(total,m,Q)],dvd(p,Q),[C],['hyp'],apply('nat_prime_dvd_choose_add',[p,m,n],['hyp',mLt,nLt,pLe]));
const cover=gen(p,intros(2,pChoose));
const Sdiv=invoke([X],[lt(0,X),sf(X),every([P],impl(Pr(P),dvd(P,X),dvd(P,C)))],dvd(X,C),[S],[Spos,sfS,cover],use('scope_primorial_sf_cover',C));
const final=factor(S,C,z,witness(z,via(mul(mul(base,S),z),congr(t,mul(t,z),prim,mul(base,S),sym()),mul(base,mul(S,z)),'ring',congr(t,mul(base,t),mul(S,z),C))),Sdiv);
lemma('scope_primorial_choose_dvd',[m,n,prim,base,S,C],hs,dvd(prim,mul(base,C)),final);
lemma('scope_primorial_choose_le',[m,n,prim,base,S,C],[...hs,lt(0,base)],le(prim,mul(base,C)),dvdLE(prim,mul(base,C),apply('scope_primorial_choose_dvd',[m,n,prim,base,S,C]),nonzero(mul(base,C),posMul(base,C,'hyp',apply('choose_positive',[total,m,C],[trans(m,m,total,refl(m),use('le_add_right',m,n)),'hyp'])))));
}
const F=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_primorial_binomial_bundle',[],[],and(F('scope_primorial_sf_bundle'),and(F('scope_primorial_split_bundle'),and(F('scope_primorial_choose_dvd'),F('scope_primorial_choose_le')))),both(use('scope_primorial_sf_bundle'),both(use('scope_primorial_split_bundle'),both(use('scope_primorial_choose_dvd'),use('scope_primorial_choose_le')))));export const helpers=[...entries].filter(([id])=>id.startsWith('scope_primorial_')).map(([id,r])=>[id,r.formula,r.script]);
