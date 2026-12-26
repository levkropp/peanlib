import '../../tools/proofs.mjs';import {entries,v,vars,s,add,mul,eq,lt,le,neg,impl,and,conj,every,all,intro,intros,mp,both,left,right,lemma,apply,use,request,witness,gen,via,rw,sym,absurd,spec,have,cases} from '../../tools/calculus.mjs';
import {refl,zero,ltLe,conflict,convert,timesLt,notLe,change,weaken} from '../../tools/order.mjs';
import {divides as dvd} from '../../tools/sequence.mjs';import {pos,dvdLE} from '../../tools/divisibility.mjs';
const [n,m,d,a,b]=vars('n m d a b');const D=(n,d)=>and(neg(eq(n,0)),dvd(d,n)),M=(n,d)=>conj(lt(0,d),le(d,n),dvd(d,n));
lemma('scope_div_ext_bounds',[n,d],[D(n,d)],M(n,d),
  have(neg(eq(n,0)),left(dvd(d,n)),have(dvd(d,n),right(neg(eq(n,0))),both(pos(d,intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),d,0,'hyp','hyp')])))),both(dvdLE(d,n),'hyp')))));
const less0=left(and(le(d,n),dvd(d,n))), bound=left(dvd(d,n),right(lt(0,d)));
const nonzeroN=intro(conflict(0,d,less0,change(t=>le(d,t),n,0,'hyp',bound)));
lemma('scope_div_ext_active',[n,d],[M(n,d)],D(n,d),both(nonzeroN,right(le(d,n),right(lt(0,d)))));
import {prime as Pr,either} from '../../tools/sequence.mjs';import {bound as prBound,primeNz,primeNu,nonunitDvd} from '../../tools/prime.mjs';import {strict,ne,fromEq,trans} from '../../tools/order.mjs';import {withPrime} from '../../tools/prime-divisors.mjs';
const R=(n,d)=>and(M(n,d),lt(d,n)),PF=(n,d)=>and(Pr(d),M(n,d)),O=(d,n)=>either(eq(d,1),eq(d,n)),I=(a,b)=>and(impl(a,b),impl(b,a));
const member=(n,d,h)=>apply('scope_div_ext_active',[n,d],[h]);const dvdOf=(n,d,h)=>right(neg(eq(n,0)),member(n,d,h));const nzOf=(n,d,h)=>left(dvd(d,n),member(n,d,h));
const mem=(n,d,nz,hd)=>apply('scope_div_ext_bounds',[n,d],[both(nz,hd)]);
const dprime=apply('nat_dvd_prime',[n,d],['hyp']);
const dvForward=intro(mp(dvd(d,n),left(impl(O(d,n),dvd(d,n)),dprime),dvdOf(n,d)));
const dvReverse=intro(mem(n,d,primeNz(n),mp(O(d,n),right(impl(dvd(d,n),O(d,n)),dprime))));
lemma('scope_prime_divisor_set',[n],[Pr(n)],all(d,I(M(n,d),O(d,n))),gen(d,both(dvForward,dvReverse)));
const neqSelf=intro(mp(lt(d,d),use('lt_irrefl',d),change(t=>lt(d,t),n,d,sym(),right(M(n,d)))));
const properForward=intro(cases(eq(d,1),eq(d,1),'hyp',absurd(mp(eq(d,n),neqSelf,nonunitDvd(n,d,'hyp',dvdOf(n,d,left(lt(d,n))))))));
const properReverse=intro(both(mem(n,d,primeNz(n),change(t=>dvd(t,n),1,d,sym(),use('one_divides',n))),change(t=>lt(t,n),1,d,sym(),prBound(n))));
lemma('scope_prime_proper_set',[n],[Pr(n)],all(d,I(R(n,d),eq(d,1))),gen(d,both(properForward,properReverse)));const PRSet=n=>{const x=v('proper');return all(x,I(R(n,x),eq(x,1)))};const z=v('z');const prRule=(n,d)=>I(R(n,d),eq(d,1));
const oneProper=mp(eq(1,1),right(impl(R(n,1),eq(1,1)),spec(d,prRule(n,d),1)),'ring');
const nzByLt=intro(conflict(1,0,change(t=>lt(1,t),n,0,'hyp','hyp'),zero(1)));
const properContra=mp(eq(d,1),'hyp',mp(R(n,d),left(impl(eq(d,1),R(n,d)),spec(z,prRule(n,z),d)),both(mem(n,d,'hyp','hyp'),strict(d,n,dvdLE(d,n),'hyp'))));
const primeFromProper=intro(have(lt(1,n),right(M(n,1),oneProper),have(neg(eq(n,0)),nzByLt,both('hyp',gen(d,intros(2,['dne',intro(properContra)]))))));
lemma('scope_proper_set_prime',[n],[],I(PRSet(n),Pr(n)),both(primeFromProper,intro(apply('scope_prime_proper_set',[n],['hyp']))));
const prNotOne=(d,h)=>primeNu(d,h);
lemma('scope_primefactors_prime',[n],[Pr(n)],all(d,I(PF(n,d),eq(d,n))),gen(d,both(intro(nonunitDvd(n,d,'hyp',dvdOf(n,d,right(Pr(d))),prNotOne(d,left(M(n,d))))),intro(change(t=>PF(n,t),n,d,sym(),both('hyp',mem(n,n,primeNz(n),use('divides_self',n))))))));
lemma('scope_primefactors_filter_prime',[n],[],all(d,I(PF(n,d),and(M(n,d),Pr(d)))),gen(d,both(intro(both(right(Pr(d)),left(M(n,d)))),intro(both(right(M(n,d)),left(Pr(d)))))));
const nzm = intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),m,0,'hyp','hyp')])));
const PA=and(PF(n,d),dvd(d,m)),PB=PF(m,d);
lemma('scope_primefactors_filter_dvd',[n,m],[neg(eq(n,0)),dvd(m,n)],all(d,I(PA,PB)),gen(d,both(intro(both(left(M(n,d),left(dvd(d,m))),mem(m,d,nzm,right(PF(n,d))))),intro(have(M(m,d),right(Pr(d)),have(dvd(d,m),dvdOf(m,d),both(both(left(M(m,d)),mem(n,d,'hyp',apply('dvd_trans',[d,m,n],['hyp','hyp']))),'hyp')))))));
lemma('scope_primefactors_zero',[],[],all(d,neg(PF(0,d))),gen(d,intro(mp(eq(0,0),nzOf(0,d,right(Pr(d))),'ring'))));
lemma('scope_primefactors_one',[],[],all(d,neg(PF(1,d))),gen(d,intro(mp(dvd(d,1),apply('nat_prime_not_dvd_one',[d],[left(M(1,d))]),dvdOf(1,d,right(Pr(d)))))));
const Empty=n=>all(d,neg(PF(n,d)));const emptyAt=n=>either(eq(n,0),eq(n,1));
const emptyForward=intros(2,['dne',intro(withPrime(n,d,mp(PF(n,d),spec(z,neg(PF(n,z)),d),both('hyp',mem(n,d,'hyp','hyp')))))]);
const emptyReverse=intro(cases(Empty(n),eq(n,0),change(t=>Empty(t),0,n,sym(),use('scope_primefactors_zero')),change(t=>Empty(t),1,n,sym(mp(neg(eq(n,0)),'hyp')),use('scope_primefactors_one'))));
lemma('scope_primefactors_empty',[n],[],I(Empty(n),emptyAt(n)),both(emptyForward,emptyReverse));
const ids=['scope_div_ext_bounds','scope_div_ext_active','scope_prime_divisor_set','scope_prime_proper_set','scope_proper_set_prime','scope_primefactors_prime','scope_primefactors_filter_prime','scope_primefactors_filter_dvd','scope_primefactors_zero','scope_primefactors_one','scope_primefactors_empty'];const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};function pack(xs){return xs.length===1?xs[0]:both(xs[0],pack(xs.slice(1)))};
lemma('scope_div_prime_bundle',[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))));
import{prover,saveResult,installReplayArtifacts}from '../../tools/prover.mjs';import fs from 'node:fs';import path from 'node:path';const w=prover([]);try{const proof=request('scope_div_prime_bundle'),task=[...proof.slice(0,2),'?'];const r=await w.verify(task,proof,{retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(x=>({reason:x.reason,path:x.path,goal:x.goal}))).slice(0,5000));process.exitCode=1}else{const o=path.resolve('.work/nat-divisor-prime130/evidence/scope_div_prime_bundle');fs.mkdirSync(path.dirname(o),{recursive:true});saveResult(r,o);installReplayArtifacts(r,o);console.log('VERIFIED',o)}}finally{await w.close()}




