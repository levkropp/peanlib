import {primeCountingBelow as B} from '../../survey/nat-prime-count-surj/count-helpers.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,lemma,use,apply,both,pack,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,gap,via,sym,congr,invoke,induct,spec,have,cases,witness,witnesses,absurd,rw} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../tools/order.mjs';
import {prime as Pr} from '../../tools/sequence.mjs';
import {forward,reverse,pos,addRightCan} from '../../tools/divisibility.mjs';
import {bound,nonzero} from '../../tools/prime.mjs';
const [n,p,q,x,y,z,b,t,k,u,w,r,j,a,d,e]=vars('index prime candidate count1 count2 count3 bound target offset u w r j a d e');
const mono=(p,q,x,y,h='hyp',pb='hyp',qb='hyp')=>{let [a,b]=vars('mono val1 val2');return invoke([a,b],[B(p,a),B(q,b)],le(a,b),[x,y],[pb,qb],apply('scope_prime_count_mono_below',[p,q],[h]))};
const total=(p,u,body)=>obtain(u,B(p,u),use('scope_prime_count_total',p),body);
const unique=(p,x,y,h='hyp',k='hyp')=>{let [a,d,j]=vars('unique value1 value2 bound');return invoke([j,a,d],[B(j,a),B(j,d)],eq(a,d),[p,x,y],[h,k],use('scope_prime_count_unique'))};
const hit=(p,x,y,a='hyp',b='hyp',c='hyp')=>mp(Pr(p),left(imp(neg(Pr(p)),eq(y,x)),apply('scope_prime_count_at_succ',[p,x,y],[a,b])),c);
const miss=(p,x,y,a='hyp',b='hyp',c='hyp')=>mp(neg(Pr(p)),right(imp(Pr(p),eq(y,s(x))),apply('scope_prime_count_at_succ',[p,x,y],[a,b])),c);
const cutoff=(n,p)=>{const [k,v]=vars('earlier cutoffCount');return all(k,imp(lt(k,p),all(v,imp(B(s(k),v),le(v,n)))))};
export const Nth=(n,p)=>and(B(s(p),s(n)),cutoff(n,p));
const minBound=(q,v)=>{const [k,w]=vars('prior value');return invoke([k],[lt(k,p)],all(w,imp(B(s(k),w),le(w,n))),[q],[change(t=>lt(q,t),s(q),p,sym(),refl(s(q)))],right(B(s(p),s(n))))};
const pNonzero=intro(mp(eq(s(n),0),nonzero(s(n),posSucc(n)),unique(1,s(n),0,change(t=>B(t,s(n)),s(p),1,congr(a,s(a),p,0),left(cutoff(n,p))),use('scope_prime_count_below_one'))));
const priorCut=invoke([j],[B(s(q),j)],le(j,n),[x],[change(t=>B(t,x),p,s(q),'hyp','hyp')],minBound(q,x));
const countLe=obtain(q,eq(p,s(q)),posPred(p,pos(p,pNonzero)),priorCut);
const badMiss=mp(lt(n,n),use('lt_irrefl',n),change(t=>le(t,n),x,s(n),sym(miss(p,x,s(n),'hyp',left(cutoff(n,p)),'hyp')),countLe));
const positivePrime=cases(Pr(p),Pr(p),'hyp',absurd(badMiss));
const countEq=addRightCan(x,n,1,via(s(x),'ring',s(n),sym(hit(p,x,s(n),'hyp',left(cutoff(n,p)),positivePrime)),'ring'));
const charForward=total(p,x,have(Pr(p),positivePrime,pack('hyp',change(t=>B(p,t),x,n,countEq,'hyp'))));
const earlier=gens([q],intro(gen(x,intro(mono(s(q),p,x,n,'hyp','hyp','hyp')))));
const charReverse=pack(apply('scope_prime_count_hit',[p,n],['hyp','hyp']),earlier);
lemma('scope_prime_nth_characterize',[n,p],[],['iff',Nth(n,p),and(Pr(p),B(p,n))],both(intro(charForward),intro(unpack([Pr(p),B(p,n)],'hyp',charReverse))));
const witnessIn=(b,t)=>{let p=v('prime witness');return ex(p,conj(lt(p,b),Pr(p),B(p,t)))};
const inter=b=>every([x,t],impl(B(b,x),lt(t,x),witnessIn(b,t)));
const base=gens([x,t],intros(2,absurd(conflict(t,0,change(j=>lt(t,j),x,0,apply('scope_prime_count_at_zero',[x]),'hyp'),zero(t)))));
const early=obtain(p,conj(lt(p,b),Pr(p),B(p,t)),invoke([j,a],[B(b,j),lt(a,j)],witnessIn(b,a),[z,t],['hyp','hyp']),unpack([lt(p,b),Pr(p),B(p,t)],'hyp',witness(p,pack(ltLe(p,b,s(b),'hyp',use('le_succ',b)), 'hyp','hyp'))));
const lateHit=witness(b,pack(refl(s(b)),'hyp',change(v=>B(b,v),z,t,sym(eqLE(t,z,unsucc(t,z,change(v=>lt(t,v),x,s(z),hit(b,z,x),'hyp')),notLt(t,z,'hyp'))),'hyp')));
const lateMiss=absurd(mp(lt(t,z),'hyp',change(v=>lt(t,v),x,z,miss(b,z,x),'hyp')));
const step=gens([x,t],intros(2,total(b,z,cases(witnessIn(s(b),t),lt(t,z),early,cases(witnessIn(s(b),t),Pr(b),lateHit,lateMiss)))));
lemma('scope_prime_nth_witness_bounded',[],[],all(b,inter(b)),induct(b,base,step));
const tSurj=obtain(b,B(b,s(n)),spec(t,ex(w,B(w,t)),s(n),use('scope_prime_count_surj_below_value')),obtain(p,conj(lt(p,b),Pr(p),B(p,n)),invoke([x,t],[B(b,x),lt(t,x)],witnessIn(b,t),[s(n),n],['hyp',refl(s(n))],spec(j,inter(j),b,use('scope_prime_nth_witness_bounded'))),unpack([lt(p,b),Pr(p),B(p,n)],'hyp',witness(p,reverse(Nth(n,p),and(Pr(p),B(p,n)),use('scope_prime_nth_characterize',n,p),pack('hyp','hyp'))))));
lemma('scope_prime_nth_total',[],[],all(n,ex(p,Nth(n,p))),gen(n,tSurj));
const pChar=forward(Nth(n,p),and(Pr(p),B(p,n)),use('scope_prime_nth_characterize',n,p)),qChar=forward(Nth(n,q),and(Pr(q),B(q,n)),use('scope_prime_nth_characterize',n,q));
const clash=(a,b)=>conflict(n,n,mono(s(a),b,s(n),n,'hyp',apply('scope_prime_count_hit',[a,n]),'hyp'),refl(n));
const lbad=intro(clash(p,q)),rbad=intro(clash(q,p));
const one=unpack([Pr(p),B(p,n)],pChar,unpack([Pr(q),B(q,n)],qChar,eqLE(p,q,notLt(q,p,rbad),notLt(p,q,lbad))));
lemma('scope_prime_nth_unique',[n,p,q],[Nth(n,p),Nth(n,q)],eq(p,q),one);
const gapProp=k=>all(x,imp(B(add(2,k),x),le(x,k)));
const gapBase=gen(x,intro(fromEq(x,0,unique(2,x,0,change(t=>B(t,x),add(2,0),2,'ring','hyp'),use('scope_prime_count_below_two')))));
const kAt=invoke([j],[B(add(2,k),j)],le(j,k),[z],['hyp']);
const kStepHit=change(t=>le(t,s(k)),s(z),x,sym(hit(add(2,k),z,x,'hyp',change(t=>B(t,x),add(2,s(k)),s(add(2,k)),'ring','hyp'))),succLe(z,k,kAt));
const kStepMiss=change(t=>le(t,s(k)),z,x,sym(miss(add(2,k),z,x,'hyp',change(t=>B(t,x),add(2,s(k)),s(add(2,k)),'ring','hyp'))),trans(z,k,s(k),kAt,use('le_succ',k)));
const gapStep=gen(x,intro(total(add(2,k),z,cases(le(x,s(k)),Pr(add(2,k)),kStepHit,kStepMiss))));
lemma('scope_prime_count_from_two_bound',[],[],all(k,gapProp(k)),induct(k,gapBase,gapStep));
const boundProof=unpack([Pr(p),B(p,n)],pChar,obtain(k,eq(add(2,k),p),bound(p),convert(add(n,2),p,add(2,n),add(2,k),plus(2,2,n,k,refl(2),invoke([j],[B(add(2,k),j)],le(j,k),[n],[change(t=>B(t,n),p,add(2,k),sym(),'hyp')],spec(j,gapProp(j),k,use('scope_prime_count_from_two_bound')))),'ring','hyp')));
lemma('scope_prime_nth_bound',[n,p],[Nth(n,p)],le(add(n,2),p),boundProof);
const labels=['scope_prime_count_total','scope_prime_count_constructive_surj','factorial_total','scope_prime_nth_characterize','scope_prime_nth_witness_bounded','scope_prime_nth_total','scope_prime_nth_unique','scope_prime_nth_bound'];const f=k=>{let r=entries.get(k);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_prime_nth_bundle',[],[],conj(...labels.map(f)),pack(...labels.map(k=>use(k))));

import {divides as D} from '../../tools/sequence.mjs';
const primes=new Map([[2,'two'],[3,'three'],[5,'five'],[7,'seven'],[11,'eleven']]);
const factors=new Map([[4,2],[6,2],[8,2],[9,3],[10,2]]);
let vcount=0,ct=use('scope_prime_count_below_two');const bproof=new Map(),facts=[];
for(let z=2;z<=11;z++){
 bproof.set(z,ct);
 if(primes.has(z)){
   const primeProof=use('nat_prime_'+primes.get(z));
   const val=vcount;
   const graphProof=reverse(Nth(val,z),and(Pr(z),B(z,val)),use('scope_prime_nth_characterize',val,z),pack(primeProof,ct));
   const id='scope_prime_nth_const_'+val;lemma(id,[],[],Nth(val,z),graphProof);facts.push(id);
   ct=apply('scope_prime_count_hit',[z,vcount],[ct,primeProof]);vcount++;
 }else{
   const d=factors.get(z);if(!d)throw Error('missing factor');
   const nonPrime=apply('nat_not_prime_of_dvd_of_lt',[d,z],[witness(z/d,'ring'),witness(d-2),witness(z-d-1)]);
   ct=apply('scope_prime_count_miss',[z,vcount],[ct,nonPrime]);
 }
}
const consts=conj(...facts.map(id=>entries.get(id).goal));lemma('scope_prime_nth_constants',[],[],consts,pack(...facts.map(id=>use(id))));
lemma('scope_prime_nth_extended_bundle',[],[],and(entries.get('scope_prime_nth_bundle').goal,consts),pack(use('scope_prime_nth_bundle'),use('scope_prime_nth_constants')));
export const helpers=[...entries].map(([k,r])=>[k,r.formula,r.script]);

