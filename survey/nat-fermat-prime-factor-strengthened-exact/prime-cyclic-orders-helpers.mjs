import '../../tools/proofs.mjs'
import './prime-cyclic-period-helpers.mjs'
import {Per,least,getLeast,multPeriod,openPer} from './prime-cyclic-period-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul} from '../../tools/order.mjs'
import {power as P,modEq as M,coprime as C} from '../../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {iff,forward,reverse,pos,factor,dvdLE} from '../../tools/divisibility.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {zeroPower,peelPower,stepPower,monoPow} from '../../tools/power.mjs'
import {sameMod,msym,mtrans,changeM} from '../../tools/modular.mjs'
import {commonOne,selfDvd,dividesThrough} from '../../tools/euclid.mjs'
import {cancelCoprime,factorLeft,factorRight} from '../../tools/scaling.mjs'
import {outL} from '../../tools/lcm.mjs'
import {primeSplit,primeC,bound,nonzero,primeNz} from '../../tools/prime.mjs'
import {strongInduction,withPrime} from '../../tools/prime-divisors.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
const [m,a,b,d,e,k,r,x,y,z,p,q,t,u,w,h,g,n,L,df,Q,F,A,B]=vars('mod a b d e k r x y z p q t u w h g n L factor Q F A B')
const orderPred=(m,a,d)=>{const k=v('exp');return all(k,iff(Per(m,a,k),dvd(d,k)))};
const Ord=(m,a,d)=>and(lt(0,d),orderPred(m,a,d));
const positiveOrd=(m,a,d,h)=>left(orderPred(m,a,d),h);
const ordIff=(m,a,d,k,h)=>{const t=v('exp');return spec(t,iff(Per(m,a,t),dvd(d,t)),k,right(lt(0,d),h))};
const ordDvd=(m,a,d,k,h,p)=>forward(Per(m,a,k),dvd(d,k),ordIff(m,a,d,k,h),p);
const ordPer=(m,a,d,k,h,p)=>reverse(Per(m,a,k),dvd(d,k),ordIff(m,a,d,k,h),p);
const ltOfDvd=(d,k,h,p)=>dvdLE(d,k,h,p);
const fromLeast=both('hyp',gen(k,both(intro(apply('lucas_min_period_divides',[m,a,d,k])),intro(factor(d,k,q,change(t=>Per(m,a,t),mul(d,q),k,'hyp',multPeriod(m,a,d,q)))))));
console.log('register primitive_order_from_period');lemma('primitive_order_from_period',[m,a,n],[lt(0,n),Per(m,a,n)],ex(d,Ord(m,a,d)),obtain(d,conj(lt(0,d),le(d,n),Per(m,a,d),least(m,a,d)),getLeast(m,a,n,'hyp','hyp'),unpack([lt(0,d),le(d,n),Per(m,a,d),least(m,a,d)],'hyp',witness(d,fromLeast))));
const twoPowers=(a,b,k,x,y)=>{const [t,u,v]=vars('exp left right');return invoke([u,v],[P(a,k,u),P(b,k,v)],P(mul(a,b),k,mul(u,v)),[x,y],[],spec(t,every([u,v],impl(P(a,t,u),P(b,t,v),P(mul(a,b),t,mul(u,v)))),k,use('power_mul_bases',a,b)))};
const prodPeriod=openPer(m,a,k,x,openPer(m,b,k,y,witness(mul(x,y),both(twoPowers(a,b,k,x,y),changeM(m,mul(x,y),1,mul(x,y),mul(1,1),apply('nat_mod_eq_mul',[m,x,1,y,1]),'ring','ring')))));
console.log('register primitive_period_mul');lemma('primitive_period_mul',[m,a,b,k],[Per(m,a,k),Per(m,b,k)],Per(m,mul(a,b),k),prodPeriod);
const prodEq=samePower(mul(a,b),k,z,mul(x,y),'hyp',twoPowers(a,b,k,x,y));
const prodM=change(t=>M(m,t,1),z,mul(x,y),prodEq,'hyp');
const reduceM=changeM(m,mul(x,y),x,mul(x,y),mul(x,1),apply('nat_mod_eq_mul_left',[m,y,1,x]),'ring','ring');
const dropPeriod=openPer(m,mul(a,b),k,z,openPer(m,b,k,y,readPower(a,k,x,witness(x,both('hyp',mtrans(m,x,mul(x,y),1,msym(m,mul(x,y),x,reduceM),prodM))))));
console.log('register primitive_period_mul_cancel');lemma('primitive_period_mul_cancel',[m,a,b,k],[Per(m,mul(a,b),k),Per(m,b,k)],Per(m,a,k),dropPeriod);
const prodOrdPer=apply('primitive_period_mul',[m,a,b,k],[ordPer(m,a,d,k,'hyp',dividesThrough(d,mul(d,e),k,factorLeft(d,e),'hyp')),ordPer(m,b,e,k,'hyp',dividesThrough(e,mul(d,e),k,factorRight(d,e),'hyp'))]);
const timesD=(a,b,d,e,k)=>ordDvd(m,a,d,mul(k,e),'hyp',apply('primitive_period_mul_cancel',[m,a,b,mul(k,e)],[multPeriod(m,mul(a,b),k,e,'hyp'),ordPer(m,b,e,mul(k,e),'hyp',factorRight(k,e))]));
const dvdD=cancelCoprime(d,k,e,timesD(a,b,d,e,k),'hyp');
const pSwap=change(t=>Per(m,t,k),mul(a,b),mul(b,a),'ring','hyp');
const timesE=ordDvd(m,b,e,mul(k,d),'hyp',apply('primitive_period_mul_cancel',[m,b,a,mul(k,d)],[multPeriod(m,mul(b,a),k,d,pSwap),ordPer(m,a,d,mul(k,d),'hyp',factorRight(k,d))]));
const dvdE=cancelCoprime(e,k,d,timesE,apply('coprime_symm',[d,e]));
const prodOrdDvd=outL(d,e,mul(d,e),k,dvdD,dvdE,apply('lcm_of_coprime',[d,e]));
console.log('register primitive_order_mul_coprime');lemma('primitive_order_mul_coprime',[m,a,b,d,e],[Ord(m,a,d),Ord(m,b,e),C(d,e)],Ord(m,mul(a,b),mul(d,e)),both(posMul(d,e,positiveOrd(m,a,d),positiveOrd(m,b,e)),gen(k,both(intro(prodOrdDvd),intro(prodOrdPer)))));
const powExponent=(a,k,x,r,z)=>{const [j,u]=vars('exp value');return invoke([j,u],[P(x,j,u)],P(a,mul(k,j),u),[r,z],[],apply('power_mul_exponents',[a,k,x]))};
const forwardPower=openPer(m,b,r,z,witness(z,both(powExponent(a,k,b,r,z),'hyp')));
const backwardPower=openPer(m,a,mul(k,r),z,readPower(b,r,w,
  witness(w,both('hyp',change(t=>M(m,t,1),z,w,samePower(a,mul(k,r),z,w,'hyp',powExponent(a,k,b,r,w)),'hyp')))));
console.log('register primitive_period_power');lemma('primitive_period_power',[m,a,k,b,r],[P(a,k,b)],iff(Per(m,b,r),Per(m,a,mul(k,r))),both(intro(forwardPower),intro(backwardPower)));
const primeDivPower=(p,a,k)=>all(z,impl(P(a,k,z),dvd(p,z),dvd(p,a)));
const primePowBase=gen(z,intros(2,absurd(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),change(t=>dvd(p,t),z,1,zeroPower(a,z),'hyp')))));
const [i0,z0]=vars('indExp indVal');
const primePowIH=invoke([z0],[P(a,k,z0),dvd(p,z0)],dvd(p,a),[x]);
const primePowStep=gen(z,intros(2,peelPower(a,k,z,x,cases(dvd(p,a),dvd(p,x),primePowIH,primeSplit(p,x,a,'hyp',change(t=>dvd(p,t),z,mul(x,a),'hyp','hyp'))))));
console.log('register primitive_prime_div_power');lemma('primitive_prime_div_power',[p,a],[Pr(p)],all(k,primeDivPower(p,a,k)),induct(k,primePowBase,primePowStep));
const rep=(p,k,d)=>{const y=v('power');return all(y,imp(P(p,k,y),eq(d,y)))};
const DRep=(p,k,d)=>{const t=v('exp');return ex(t,and(le(t,k),rep(p,t,d)))};
const repGoal=(p,k)=>{const [d,x]=vars("div value");return every([d,x],impl(P(p,k,x),dvd(d,x),DRep(p,k,d)))};
const repOne=gen(y,intro(via(1,'hyp',sym(zeroPower(p,y)))));
const repBase=gens([d,x],intros(2,have(eq(d,1),apply('dvd_one',[d],[change(t=>dvd(d,t),x,1,zeroPower(p,x),'hyp')]),witness(0,both(zero(0),repOne)))));
const [ip,id,ix,iy]=vars('power exp divisor value');
const dividesP=invoke([iy],[P(p,s(k),iy),dvd(q,iy)],dvd(q,p),[x],['hyp',dividesThrough(q,d,x)],spec(ip,primeDivPower(q,p,ip),s(k),apply('primitive_prime_div_power',[q,p])));
const qeq=forward(dvd(q,p),eq(q,p),apply('nat_prime_dvd_prime_iff_eq',[q,p]),dividesP);
const dp=change(t=>dvd(t,d),q,p,qeq,'hyp');
const [r0]=vars('factor');
import {mulCancel} from '../../tools/mod-cancel.mjs'
const cDvdY=obtain(r0,eq(mul(d,r0),x),'hyp',witness(r0,mulCancel(mul(t,r0),y,p,via(mul(mul(p,t),r0),'ring',mul(d,r0),congr(w,mul(w,r0),mul(p,t),d),x,'hyp','hyp'),primeNz(p))));
const repIH=invoke([id,ix],[P(p,k,ix),dvd(id,ix)],DRep(p,k,id),[t,y],['hyp',cDvdY]);
const newRep=gen(z,intro(readPower(p,r,b,via(mul(p,t),sym(),mul(p,b),congr(w,mul(p,w),t,b,invoke([iy],[P(p,r,iy)],eq(t,iy),[b])),mul(b,p),'ring',samePower(p,s(r),mul(b,p),z,stepPower(p,r,b),'hyp')))));
const repNext=obtain(r,and(le(r,k),rep(p,r,t)),repIH,unpack([le(r,k),rep(p,r,t)],'hyp',witness(s(r),both(succLe(r,k),newRep))));
const repNonone=withPrime(d,q,factor(p,d,t,peelPower(p,k,x,y,repNext),dp));
const repStep=gens([d,x],intros(2,cases(DRep(p,s(k),d),eq(d,1),witness(0,both(zero(s(k)),repOne)),repNonone)));
console.log('register primitive_prime_power_divisor');lemma('primitive_prime_power_divisor',[p],[Pr(p)],all(k,repGoal(p,k)),induct(k,repBase,repStep));
const pv=invoke([id,ix],[P(p,s(k),ix),dvd(id,ix)],DRep(p,s(k),id),[d,x],[],spec(ip,repGoal(p,ip),s(k),apply('primitive_prime_power_divisor',[p])));
const qproper=obtain(r,and(le(r,s(k)),rep(p,r,d)),pv,unpack([le(r,s(k)),rep(p,r,d)],'hyp',cases(dvd(d,y),eq(r,s(k)),
 absurd(mp(eq(d,x),'hyp',invoke([iy],[P(p,r,iy)],eq(d,iy),[x],[change(t=>P(p,t,x),s(k),r,sym(),'hyp')]))),
 readPower(p,r,w,change(t=>dvd(t,y),w,d,sym(invoke([iy],[P(p,r,iy)],eq(d,iy),[w])),apply('power_dvd_of_le',[p,r,k,w,y],[unsucc(r,k,strict(r,s(k))), 'hyp','hyp']))))));
console.log('register primitive_prime_power_proper_divisor');lemma('primitive_prime_power_proper_divisor',[p,k,x,y,d],[Pr(p),P(p,s(k),x),P(p,k,y),dvd(d,x),neg(eq(d,x))],dvd(d,y),qproper);
const splitRep=(q,t)=>{const [e,Q,d]=vars('exp Q d');return exists([e,Q,d],conj(P(q,e,Q),eq(t,mul(Q,d)),neg(dvd(q,d))))};
const splitGoal=(q,t)=>imp(lt(0,t),splitRep(q,t));
const splitStep=(T,ih)=>intro(cases(splitRep(q,T),dvd(q,T),factor(q,T,u,have(lt(0,u),pos(u,intro(mp(eq(T,0),nonzero(T,'hyp'),via(mul(q,u),sym(),rw(u,0,'hyp'))))),have(lt(u,T),change(t=>lt(u,t),mul(q,u),T,'hyp',change(t=>lt(t,mul(q,u)),mul(1,u),u,'ring',timesLt(1,q,u,u,bound(q),'hyp',refl(u)))),obtainAll([e,Q,d],conj(P(q,e,Q),eq(u,mul(Q,d)),neg(dvd(q,d))),mp(lt(0,u),ih(u,'hyp')),unpack([P(q,e,Q),eq(u,mul(Q,d)),neg(dvd(q,d))],'hyp',witnesses([s(e),mul(Q,q),d],pack(stepPower(q,e,Q),via(mul(q,u),sym(),mul(q,mul(Q,d)),congr(w,mul(q,w),u,mul(Q,d)),'ring'),'hyp'))))))),witnesses([0,1,T],pack(use('power_start',q),'ring','hyp'))));
console.log('register primitive_prime_power_split');lemma('primitive_prime_power_split',[q],[Pr(q)],all(t,splitGoal(q,t)),strongInduction(t=>splitGoal(q,t),splitStep));
const orderIds=['primitive_order_from_period','primitive_order_mul_coprime','primitive_period_power','primitive_prime_power_divisor','primitive_prime_power_proper_divisor','primitive_prime_power_split'];const bundle=conj(...orderIds.map(id=>{const e=entries.get(id);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}));lemma('scope_primitive_order_foundation',[],[],bundle,pack(...orderIds.map(id=>use(id))));

export {Ord,positiveOrd,ordIff,ordDvd,ordPer,splitRep,splitGoal};
