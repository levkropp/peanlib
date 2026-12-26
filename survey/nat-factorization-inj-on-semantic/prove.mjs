import {factorization as F,facAt} from './factorization-helpers.mjs';import {primeFacLe} from './divisor-valuation-helpers.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,impl,and,conj,every,all,intro,intros,mp,both,left,right,lemma,apply,use,request,witness,gen,gens,via,rw,sym,absurd,spec,have,cases,obtain,invoke,induct,congr,unpack} from '../../tools/calculus.mjs';
import {refl,zero,ltLe,conflict,convert,timesLt,notLe,change,weaken,fromEq,ne} from '../../tools/order.mjs';import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs';import {pos,dvdLE} from '../../tools/divisibility.mjs';import {withPrime} from '../../tools/prime-divisors.mjs';import {power as P} from '../../tools/graphs.mjs';import {readPower} from '../../tools/recursion.mjs';import {zeroPower,peelPower} from '../../tools/power.mjs';import {powPos} from '../../tools/fact.mjs';import {nonzero} from '../../tools/prime.mjs';
const [n,p,e,f,a,b,k,x,y,z,u,w,j,h]=vars('n p e f a b k x y z u w j h');const nz=t=>neg(eq(t,0));const I=(a,b)=>and(impl(a,b),impl(b,a));
const FacEq=(a,b)=>{const [p,e,f]=vars('eqPrime eqLeft eqRight');return every([p,e,f],impl(F(a,p,e),F(b,p,f),eq(e,f)))};
const eEq=(a,b,p,e,f)=>invoke([j,x,y],[F(a,j,x),F(b,j,y)],eq(x,y),[p,e,f],['hyp','hyp']);
const fwd=gen(p,intro(gens([e,f],intros(2,fromEq(e,f,eEq(a,b,p,e,f))))));
const back=gen(p,intro(gens([e,f],intros(2,fromEq(e,f,sym(eEq(a,b,p,f,e)))))));
const useDvd=(a,b,proof)=>mp(primeFacLe(a,b),left(impl(dvd(a,b),primeFacLe(a,b)),apply('scope_factorization_all_prime_le_iff_dvd',[a,b])),proof);
lemma('scope_factor_ext_injective',[a,b],[nz(a),nz(b),FacEq(a,b)],eq(a,b),apply('dvd_antisymm',[a,b],[useDvd(a,b,fwd),useDvd(b,a,back)]));
const Empty=n=>{const p=v('emptyPrime');return all(p,facAt(n,p,e=>eq(e,0)))};
const emptyAt=n=>either(eq(n,0),eq(n,1));
const zeroAt=(n,p,e)=>invoke([j],[F(n,p,j)],eq(j,0),[e]);
const posAt=(n,p,e)=>invoke([j],[F(n,p,j)],lt(0,j),[e],['hyp'],apply('scope_factorization_pos_of_dvd',[n,p]));
const emptyForward=intros(2,['dne',intro(withPrime(n,p,obtain(e,F(n,p,e),use('scope_factorization_total',n,p),mp(eq(0,e),ne(0,e,posAt(n,p,e)),sym(invoke([j,x],[F(n,j,x)],eq(x,0),[p,e]))))))]);
const emptyReverse=intro(cases(Empty(n),eq(n,0),change(t=>Empty(t),0,n,sym(),gen(p,use('scope_factorization_zero',p))),change(t=>Empty(t),1,n,sym(mp(eq(n,0),intro(mp(eq(n,0),'hyp')), 'hyp')),gen(p,use('scope_factorization_one',p)))));
// For the nonzero branch, the encoded disjunction is directly applied to n≠0.
const er=intro(cases(Empty(n),eq(n,0),change(t=>Empty(t),0,n,sym(),gen(p,use('scope_factorization_zero',p))),change(t=>Empty(t),1,n,sym(mp(nz(n),'hyp')),gen(p,use('scope_factorization_one',p)))));
lemma('scope_factor_ext_empty',[n],[],I(Empty(n),emptyAt(n)),both(emptyForward,er));
const S=(n,p)=>conj(Pr(p),dvd(p,n),nz(n));
const allNZ=(n,p,e)=>gen(j,intro(change(t=>nz(t),e,j,apply('scope_factorization_unique',[n,p,e,j]),'hyp')));
const supportForward=intro(both(['dne',intro(mp(eq(e,0),'hyp',invoke([j],[F(n,p,j)],eq(j,0),[e],['hyp'],apply('scope_factorization_nonprime',[n,p]))))],both(apply('scope_factorization_dvd_of_nonzero',[n,p],[allNZ(n,p,e)]),intro(mp(eq(e,0),'hyp',invoke([j],[F(0,p,j)],eq(j,0),[e],[change(t=>F(t,p,e),n,0,'hyp','hyp')],use('scope_factorization_zero',p)))))));
const supportReverse=intro(unpack([Pr(p),dvd(p,n),nz(n)],'hyp',intro(mp(eq(0,e),ne(0,e,posAt(n,p,e)),sym()))));
lemma('scope_factor_ext_support',[n,p,e],[F(n,p,e)],I(nz(e),S(n,p)),both(supportForward,supportReverse));
const formula=k=>{const [j,h]=vars('powResult expResult');return every([j,h],impl(P(n,k,j),F(j,p,h),eq(h,mul(k,e))))};
const base=gens([x,f],intros(2,via(0,invoke([u],[F(1,p,u)],eq(u,0),[f],[change(w=>F(w,p,f),x,1,zeroPower(n,x),'hyp')],use('scope_factorization_one',p)),'ring')));
const [t0,t1]=vars('priorPower priorFactor');const prev=invoke([t0,t1],[P(n,k,t0),F(t0,p,t1)],eq(t1,mul(k,e)),[y,w],['hyp','hyp']);
const valMul=invoke([z,j,h],[F(mul(y,n),p,z),F(y,p,j),F(n,p,h)],eq(z,add(j,h)),[f,w,e],[change(t=>F(t,p,f),x,mul(y,n),'hyp','hyp'),'hyp','hyp'],apply('scope_factorization_mul_nonzero',[p,y,n],[nonzero(y,powPos(n,k,y,pos(n))),'hyp']));
const nonzeroStep=peelPower(n,k,x,y,obtain(w,F(y,p,w),use('scope_factorization_total',y,p),via(add(w,e),valMul,add(mul(k,e),e),congr(u,add(u,e),w,mul(k,e),prev),'ring')));
const exZero=invoke([j],[F(0,p,j)],eq(j,0),[e],[change(t=>F(t,p,e),n,0,'hyp','hyp')],use('scope_factorization_zero',p));
const powZero=apply('power_zero_base',[k,x],[change(t=>P(t,s(k),x),n,0,'hyp','hyp')]);
const fZero=invoke([j],[F(0,p,j)],eq(j,0),[f],[change(t=>F(t,p,f),x,0,powZero,'hyp')],use('scope_factorization_zero',p));
const zeroStep=via(0,fZero,mul(s(k),0),'ring',congr(u,mul(s(k),u),0,e,sym(exZero)));
const step=gens([x,f],intros(2,cases(eq(f,mul(s(k),e)),eq(n,0),zeroStep,nonzeroStep)));
lemma('scope_factor_ext_pow',[n,p,e],[F(n,p,e)],all(k,formula(k)),induct(k,base,step));
const ids=['power_total','scope_factorization_zero','scope_factorization_one','scope_factorization_mul_nonzero','scope_factor_ext_pow','scope_factor_ext_injective','scope_factor_ext_empty','scope_factor_ext_support'];const whole=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};function pack(xs){return xs.length===1?xs[0]:both(xs[0],pack(xs.slice(1)))};
lemma('scope_factor_ext_bundle',[],[],conj(...ids.map(whole)),pack(ids.map(x=>use(x))));
import{prover,saveResult,installReplayArtifacts}from '../../tools/prover.mjs';import fs from 'node:fs';import path from 'node:path';const worker=prover([]);try{const proof=request('scope_factor_ext_bundle'),task=[...proof.slice(0,2),'?'];const r=await worker.verify(task,proof,{retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(x=>({reason:x.reason,path:x.path,goal:x.goal}))).slice(0,5000));process.exitCode=1}else{const o=path.resolve('.work/nat-factorization-ext131/evidence/scope_factor_ext_bundle');fs.mkdirSync(path.dirname(o),{recursive:true});saveResult(r,o);installReplayArtifacts(r,o);console.log('VERIFIED',o)}}finally{await worker.close()}



