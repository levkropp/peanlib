import './primorial-helpers.mjs';import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,all,every,ex,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,absurd} from '../../tools/calculus.mjs';import {refl,weaken,zero,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,unsucc,trans,eqLE,ltLe,timesLt} from '../../tools/order.mjs';import {entry as E,divides as dvd,prime as Pr,either} from '../../tools/sequence.mjs';import {readEntry,sameEntry} from '../../tools/entry.mjs';import {forward,reverse,iff,dvdLE,pos,factor} from '../../tools/divisibility.mjs';import {primeNz,primeNu,nonzero,bound as primeBound} from '../../tools/prime.mjs';import {selfDvd,dividesThrough} from '../../tools/euclid.mjs';import {factorLeft,factorRight,mulDivides} from '../../tools/scaling.mjs';import {mulCancel} from '../../tools/mod-cancel.mjs';import {withPrime,strongInduction} from '../../tools/prime-divisors.mjs';const [x,q,p,k,d,z,t,a,b,L,A,i,j,u,y,X,Y,P,Q,tt,n,T,m]=vars('sqX sqQ sqP sqK sqD sqZ sqT sqA sqB sqLength sqEnd sqI sqJ sqU sqY sqXX sqYY sqPP sqQQ sqTT sqN sqTarget sqM');const sf=x=>{let p=v('prime');return all(p,imp(Pr(p),neg(dvd(mul(p,p),x))))};const sfUse=(x,p,h='hyp')=>{const w=v('sfUsePrime');return invoke([w],[Pr(w)],neg(dvd(mul(w,w),x)),[p],['hyp'],h)};const dPrime=(p,q,proof)=>forward(dvd(p,q),eq(p,q),apply('nat_prime_dvd_prime_iff_eq',[p,q]),proof);const dOr=(d,x,y,h)=>forward(dvd(d,mul(x,y)),either(dvd(d,x),dvd(d,y)),apply('nat_prime_dvd_mul',[d,x,y]),h);const pIn=(p,x,y,h,not)=>cases(dvd(p,x),dvd(p,x),'hyp',absurd(mp(dvd(p,y),not,mp(neg(dvd(p,x)),dOr(p,x,y,h)))));
{
const hp2=dvd(mul(p,p),mul(x,q));
const noPq=intro(mp(eq(p,q),'hyp',dPrime(p,q,'hyp')));
const primeInX=pIn(p,x,q,dividesThrough(p,mul(p,p),mul(x,q),factorLeft(p,p),'hyp'),noPq);
const cancelEq=via(mul(mul(p,p),d),'ring',mul(x,q),'hyp',mul(mul(p,k),q),congr(t,mul(t,q),x,mul(p,k),sym()),'ring');
const cancelFirst=mulCancel(mul(p,d),mul(k,q),p,cancelEq,primeNz(p));
const primeInK=pIn(p,k,q,witness(d,'hyp'),noPq);
const squareInX=witness(z,via(mul(p,mul(p,z)),'ring',mul(p,k),congr(t,mul(p,t),mul(p,z),k),'hyp'));
const sqIn=factor(p,x,k,factor(mul(p,p),mul(x,q),d,have(eq(mul(p,d),mul(k,q)),cancelFirst,factor(p,k,z,squareInX,primeInK))),primeInX);
const equalCancel=mulCancel(mul(p,d),x,p,via(mul(mul(p,p),d),'ring',mul(x,q),'hyp',congr(t,mul(x,t),q,p,sym())),primeNz(p));
const equalChange=change(t=>dvd(t,x),p,q,'hyp',witness(d,equalCancel));
const equal=factor(mul(p,p),mul(x,q),d,mp(dvd(q,x),'hyp',equalChange));
lemma('scope_primorial_sf_mul',[x,q],[sf(x),Pr(q),neg(dvd(q,x))],sf(mul(x,q)),gen(p,intros(2,cases('bot',eq(p,q),equal,mp(dvd(mul(p,p),x),sfUse(x,p),sqIn)))));
}
const step=(i,x,y)=>and(imp(Pr(s(i)),eq(y,mul(x,s(i)))),imp(neg(Pr(s(i))),eq(y,x)));const steps=every([j,X,Y],impl(lt(j,L),E(a,b,j,X),E(a,b,s(j),Y),step(j,X,Y)));const local=(i,x,y)=>invoke([j,X,Y],[lt(j,L),E(a,b,j,X),E(a,b,s(j),Y)],step(j,X,Y),[i,x,y],['hyp','hyp','hyp']);const membership=(i,y)=>every([P],imp(Pr(P),iff(dvd(P,y),le(P,i))));const property=(i,y)=>and(sf(y),membership(i,y));const at=i=>every([Y],impl(le(i,L),E(a,b,i,Y),property(i,Y)));const base=gen(y,intros(2,both(gen(p,intros(2,mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),dividesThrough(p,mul(p,p),1,factorLeft(p,p),change(t=>dvd(mul(p,p),t),y,1,sameEntry(a,b,0,y,1),'hyp'))))),gen(p,intro(both(intro(absurd(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),change(t=>dvd(p,t),y,1,sameEntry(a,b,0,y,1),'hyp')))),intro(absurd(conflict(1,p,primeBound(p),trans(p,0,1,'hyp',zero(1)))))))))));const ih=invoke([Y],[le(i,L),E(a,b,i,Y)],property(i,Y),[x],[weaken(i,L,'hyp'),'hyp']);const prevSf=left(membership(i,x),ih),prevPrime=p=>invoke([P],[Pr(P)],iff(dvd(P,x),le(P,i)),[p],['hyp'],right(sf(x),ih));const notNew=intro(mp(le(s(i),i),use('lt_irrefl',i),forward(dvd(s(i),x),le(s(i),i),prevPrime(s(i)),'hyp')));const trueNext=mp(Pr(s(i)),left(imp(neg(Pr(s(i))),eq(y,x)),local(i,x,y)),'hyp');const falseNext=mp(neg(Pr(s(i))),right(imp(Pr(s(i)),eq(y,mul(x,s(i)))),local(i,x,y)),'hyp');const adv=gen(y,intros(2,obtain(x,E(a,b,i,x),readEntry(a,b,i),both(cases(sf(y),Pr(s(i)),change(sf,mul(x,s(i)),y,sym(trueNext),apply('scope_primorial_sf_mul',[x,s(i)],[prevSf,'hyp',notNew])),change(sf,x,y,sym(falseNext),prevSf)),gen(p,intro(apply('scope_primorial_step_prime',[i,x,y,p],['hyp',prevPrime(p),local(i,x,y)])))))));lemma('scope_primorial_trace_sf',[a,b,L,A],[E(a,b,0,1),E(a,b,L,A),steps],sf(A),left(membership(L,A),invoke([Y],[le(L,L),E(a,b,L,Y)],property(L,Y),[A],[refl(L),'hyp'],spec(i,at(i),L,induct(i,base,adv)))));
const allSq=x=>{let d=v('squarebase');return all(d,imp(dvd(mul(d,d),x),eq(d,1)))};const mulSqDvd=(p,d,h)=>factor(p,d,k,witness(mul(k,k),via(mul(mul(p,k),mul(p,k)),'ring',mul(d,mul(p,k)),congr(t,mul(t,mul(p,k)),mul(p,k),d),congr(t,mul(d,t),mul(p,k),d))),h);lemma('scope_primorial_sf_iff',[x],[],iff(sf(x),allSq(x)),both(intro(gen(d,intro(cases(eq(d,1),eq(d,1),'hyp',withPrime(d,p,absurd(mp(dvd(mul(p,p),x),sfUse(x,p),dividesThrough(mul(p,p),mul(d,d),x,mulSqDvd(p,d,'hyp'),'hyp'))),'hyp'))))),intro(gen(p,intros(2,mp(eq(p,1),primeNu(p),invoke([Q],[dvd(mul(Q,Q),x)],eq(Q,1),[p],['hyp'])))))));
{
const rule=every([P],impl(Pr(P),le(P,n),dvd(P,T)));
const prop=x=>impl(lt(0,x),le(x,n),sf(x),dvd(x,T));
const proveStep=(x,ih)=>{
const qNz=intro(mp(eq(x,0),nonzero(x,'hyp'),via(mul(p,q),sym(),mul(p,0),congr(t,mul(p,t),q,0),'ring')));
const qPos=pos(q,qNz);
const qLess=change(t=>lt(q,t),mul(p,q),x,'hyp',change(t=>lt(t,mul(p,q)),mul(1,q),q,'ring',timesLt(1,p,q,q,primeBound(p),qPos,refl(q))));
const qLe=trans(q,x,n,weaken(q,x,qLess),'hyp');
const qDvdX=change(t=>dvd(q,t),mul(p,q),x,'hyp',factorRight(p,q));
const qSf=gen(P,intros(2,mp(dvd(mul(P,P),x),sfUse(x,P),dividesThrough(mul(P,P),q,x,'hyp',qDvdX))));
const qDvdT=mp(sf(q),mp(le(q,n),mp(lt(0,q),ih(q,qLess),qPos),qLe),qSf);
const pLe=trans(p,x,n,dvdLE(p,x,'hyp',nonzero(x,'hyp')),'hyp');
const pDvdT=invoke([P],[Pr(P),le(P,n)],dvd(P,T),[p],['hyp',pLe]);
const pNotQ=intro(mp(dvd(mul(p,p),x),sfUse(x,p),factor(p,q,t,witness(t,via(mul(p,mul(p,t)),'ring',mul(p,q),congr(z,mul(p,z),mul(p,t),q),'hyp')))));
const pDvdK=pIn(p,k,q,change(t=>dvd(p,t),T,mul(k,q),via(mul(q,k),sym(),'ring'),pDvdT),pNotQ);
const finalWitness=witness(z,via(mul(mul(p,q),z),congr(t,mul(t,z),x,mul(p,q),sym()),mul(q,mul(p,z)),'ring',mul(q,k),congr(t,mul(q,t),mul(p,z),k),'hyp'));
const composite=withPrime(x,p,factor(p,x,q,factor(q,T,k,factor(p,k,z,finalWitness,pDvdK),qDvdT)),'hyp');
return intros(3,cases(dvd(x,T),eq(x,1),change(t=>dvd(t,T),1,x,sym(),use('one_divides',T)),composite));
};
lemma('scope_primorial_sf_subprod',[n,T],[rule],all(x,prop(x)),strongInduction(prop,proveStep));
}
const F=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_primorial_sf_bundle',[],[],and(F('scope_primorial_bundle'),and(F('scope_primorial_trace_sf'),and(F('scope_primorial_sf_iff'),F('scope_primorial_sf_subprod')))),both(use('scope_primorial_bundle'),both(use('scope_primorial_trace_sf'),both(use('scope_primorial_sf_iff'),use('scope_primorial_sf_subprod')))));export const helpers=[...entries].filter(([id])=>id.startsWith('scope_primorial_')).map(([id,r])=>[id,r.formula,r.script]);
