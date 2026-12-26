import {helpers as flt} from '../../survey/nat-rootlane-flt/flt-helpers.mjs';import {Ord,positiveOrd,ordDvd,ordPer} from './prime-cyclic-orders-helpers.mjs';import {Per,openPer} from './prime-cyclic-period-helpers.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,witnesses,absurd,rw} from '../../tools/calculus.mjs';
import {power as P,modEq as M,sub as S} from '../../tools/graphs.mjs';import {prime as Pr,divides as D} from '../../tools/sequence.mjs';import {refl,zero,weaken,strict,change,posSucc,posPred,eqLE} from '../../tools/order.mjs';import {powPos} from '../../tools/fact.mjs';import {pos,factor,dvdLE} from '../../tools/divisibility.mjs';import {primeNz,bound,nonunit,nonzero} from '../../tools/prime.mjs';import {dividesThrough} from '../../tools/euclid.mjs';import {readPower,samePower} from '../../tools/recursion.mjs';import {sumPower,nextPower} from '../../tools/power.mjs';import {readSub} from '../../tools/log-division.mjs';import {subEq} from '../../tools/truncated.mjs';import {mtrans,msym} from '../../tools/modular.mjs';
const [a,n,p,b,x,y,k,z,e,t,d,u,w,f,j]=vars('ferFactorA ferFactorN ferFactorP ferFactorB ferFactorX ferFactorY ferFactorK ferFactorZ ferFactorE ferFactorT ferFactorD ferFactorU ferFactorW ferFactorF ferFactorJ');
const pOneFalse=dproof=>mp(eq(p,1),nonunit(p,bound(p)),apply('dvd_one',[p],[dproof]));
lemma('scope_fer_factor_val_positive',[p,x],[Pr(p),D(p,add(x,1))],lt(0,x),pos(x,intro(pOneFalse(change(t=>D(p,t),add(x,1),1,rw(x,0,'hyp'),'hyp')))));
const aDivX=dividesThrough(p,a,x,'hyp',apply('power_dvd_of_le',[a,1,b,a,x],[powPos(2,n,b,posSucc(1)),use('power_at_one',a),'hyp']));
lemma('scope_fer_factor_base_not_dvd',[a,n,p,b,x],[Pr(p),P(2,n,b),P(a,b,x),D(p,add(x,1))],neg(D(p,a)),intro(pOneFalse(apply('dvd_remove_left',[p,x,1],[aDivX,'hyp']))));
const xPos=apply('scope_fer_factor_val_positive',[p,x]);
const squareM=factor(p,add(x,1),f,obtain(w,eq(x,s(w)),posPred(x,xPos),witnesses([0,mul(f,w)],via(add(1,mul(add(x,1),w)),rw(x,s(w),'hyp') ,add(1,mul(mul(p,f),w)),congr(t,add(1,mul(t,w)),add(x,1),mul(p,f),sym()),'ring'))));
lemma('scope_fer_factor_double_period',[a,p,b,x],[Pr(p),P(a,b,x),D(p,add(x,1))],Per(p,a,add(b,b)),witness(mul(x,x),both(sumPower(a,b,b,x,x),squareM)));
const M1=change(t=>M(p,t,1),y,x,samePower(a,b,y,x),'hyp');const plusM=change(t=>M(p,add(x,1),t),add(1,1),2,'ring',apply('nat_mod_eq_add_right',[p,x,1,1],[M1]));
const zeroM=apply('dvd_mod_eq_zero_nat',[p,add(x,1)]);const dvdTwo=apply('mod_eq_zero_dvd',[p,2],[mtrans(p,2,add(x,1),0,msym(p,add(x,1),2,plusM),zeroM)]);
const eqTwo=eqLE(p,2,dvdLE(p,2,dvdTwo,nonzero(2,posSucc(1))),bound(p));
lemma('scope_fer_factor_not_half_period',[a,p,b,x],[Pr(p),neg(eq(p,2)),P(a,b,x),D(p,add(x,1))],neg(Per(p,a,b)),intro(openPer(p,a,b,y,mp(eq(p,2),'hyp',eqTwo))));
const twice=via(mul(b,2),'ring',sym(nextPower(2,n,b,z)));const periodZ=change(t=>Per(p,a,t),add(b,b),z,twice,apply('scope_fer_factor_double_period',[a,p,b,x]));
const posZ=powPos(2,s(n),z,posSucc(1));const ordProof=apply('primitive_order_from_period',[p,a,z],[posZ,periodZ]);
const ordDivZ=ordDvd(p,a,d,z,'hyp',periodZ);const ordEq=['dne',intro(mp(Per(p,a,b),apply('scope_fer_factor_not_half_period',[a,p,b,x]),ordPer(p,a,d,b,'hyp',apply('primitive_prime_power_proper_divisor',[2,n,z,b,d],[use('nat_prime_two'),'hyp','hyp',ordDivZ,'hyp']))))];
const noDvd=apply('scope_fer_factor_base_not_dvd',[a,n,p,b,x]);const periodT=readPower(a,t,u,witness(u,both('hyp',apply('scope_flt_coprime',[p,a,t,u],['hyp',noDvd,'hyp','hyp']))));
const orderDvdT=ordDvd(p,a,d,t,'hyp',periodT);const zDvdT=change(v=>D(v,t),d,z,ordEq,orderDvdT);const withFactor=factor(z,t,k,witness(k,via(add(1,t),sym(subEq(p,1,t,weaken(1,p,bound(p)))),add(1,mul(z,k)),congr(v,add(1,v),t,mul(z,k),sym()),'ring')),zDvdT);
lemma('scope_fer_factor_modulus',[a,n,p,b,x,z],[Pr(p),neg(eq(p,2)),P(2,n,b),P(a,b,x),D(p,add(x,1)),P(2,s(n),z)],ex(k,eq(p,add(mul(k,z),1))),obtain(d,Ord(p,a,d),ordProof,readSub(p,1,t,withFactor)));
const labs=['power_total','scope_fer_factor_modulus'];const F=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_fer_factor_bundle',[],[],conj(...labs.map(F)),labs.map(id=>use(id)).reduceRight((b,a)=>both(a,b)));export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);


