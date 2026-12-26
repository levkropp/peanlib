import '../../tools/proofs.mjs';import {entries,v,vars,s,add,mul,eq,lt,le,neg,impl,and,conj,every,all,intro,intros,mp,both,left,right,lemma,apply,use,request,witness,gen,via,rw,sym,absurd,spec,have,cases} from '../../tools/calculus.mjs';
import {refl,zero,ltLe,conflict,convert,timesLt,notLe,change,weaken} from '../../tools/order.mjs';
import {divides as dvd} from '../../tools/sequence.mjs';import {pos,dvdLE} from '../../tools/divisibility.mjs';
const [n,m,d,a,b]=vars('n m d a b');const D=(n,d)=>and(neg(eq(n,0)),dvd(d,n)),M=(n,d)=>conj(lt(0,d),le(d,n),dvd(d,n));
lemma('scope_div_ext_bounds',[n,d],[D(n,d)],M(n,d),
  have(neg(eq(n,0)),left(dvd(d,n)),have(dvd(d,n),right(neg(eq(n,0))),both(pos(d,intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),d,0,'hyp','hyp')])))),both(dvdLE(d,n),'hyp')))));
const less0=left(and(le(d,n),dvd(d,n))), bound=left(dvd(d,n),right(lt(0,d)));
const nonzeroN=intro(conflict(0,d,less0,change(t=>le(d,t),n,0,'hyp',bound)));
lemma('scope_div_ext_active',[n,d],[M(n,d)],D(n,d),both(nonzeroN,right(le(d,n),right(lt(0,d)))));
import {quotient as Q} from '../../tools/graphs.mjs';import {ex,obtain} from '../../tools/calculus.mjs';
const A=(n,a,b)=>and(neg(eq(n,0)),eq(mul(a,b),n)),T=(n,a,b)=>and(M(n,a),Q(n,a,b));const Fst=(n,a)=>{const x=v('fstWitness');return ex(x,A(n,a,x))},Snd=(n,b)=>{const x=v('sndWitness');return ex(x,A(n,x,b))};const Img=(n,b)=>{const x=v('imgWitness');return ex(x,T(n,x,b))};
lemma('scope_div_pair_from_right',[n,a,b],[T(n,a,b)],A(n,a,b),
 have(M(n,a),left(Q(n,a,b)),have(D(n,a),apply('scope_div_ext_active',[n,a],['hyp']),both(left(dvd(a,n)),apply('mul_quotient_of_dvd',[a,n,b],[right(neg(eq(n,0))),right(M(n,a))])))));
lemma('scope_div_pair_to_right',[n,a,b],[A(n,a,b)],T(n,a,b),
 have(neg(eq(n,0)),left(eq(mul(a,b),n)),have(eq(mul(a,b),n),right(neg(eq(n,0))),have(M(n,a),apply('scope_div_ext_bounds',[n,a],[both('hyp',witness(b,'hyp'))]),both('hyp',apply('division_quotient',[n,a,b,0],[both(left(and(le(a,n),dvd(a,n))),via(mul(a,b),'ring','hyp'))]))))));
lemma('scope_div_pair_swap',[n,a,b],[A(n,a,b)],A(n,b,a),both(left(eq(mul(a,b),n)),via(mul(a,b),'ring',right(neg(eq(n,0))))));
lemma('scope_div_pair_right_iff',[n,a,b],[],and(impl(T(n,a,b),A(n,a,b)),impl(A(n,a,b),T(n,a,b))),both(intro(apply('scope_div_pair_from_right',[n,a,b],['hyp'])),intro(apply('scope_div_pair_to_right',[n,a,b],['hyp']))));
lemma('scope_div_pair_left_iff',[n,a,b],[],and(impl(T(n,b,a),A(n,a,b)),impl(A(n,a,b),T(n,b,a))),both(intro(apply('scope_div_pair_swap',[n,b,a],[apply('scope_div_pair_from_right',[n,b,a],['hyp'])])),intro(apply('scope_div_pair_to_right',[n,b,a],[apply('scope_div_pair_swap',[n,a,b],['hyp'])]))));
lemma('scope_div_pair_fst',[n,a],[],and(impl(Fst(n,a),M(n,a)),impl(M(n,a),Fst(n,a))),both(intro(obtain(b,A(n,a,b),'hyp',left(Q(n,a,b),apply('scope_div_pair_to_right',[n,a,b],['hyp'])))),intro(have(D(n,a),apply('scope_div_ext_active',[n,a],['hyp']),obtain(b,eq(mul(a,b),n),right(neg(eq(n,0))),witness(b,both(left(dvd(a,n)),'hyp')))))));
lemma('scope_div_pair_snd',[n,b],[],and(impl(Snd(n,b),M(n,b)),impl(M(n,b),Snd(n,b))),both(intro(obtain(a,A(n,a,b),'hyp',mp(Fst(n,b),left(impl(M(n,b),Fst(n,b)),use('scope_div_pair_fst',n,b)),witness(a,apply('scope_div_pair_swap',[n,a,b],['hyp']))))),intro(obtain(a,A(n,b,a),mp(M(n,b),right(impl(Fst(n,b),M(n,b)),use('scope_div_pair_fst',n,b)),'hyp'),witness(a,apply('scope_div_pair_swap',[n,b,a],['hyp']))))));
lemma('scope_div_pair_swap_iff',[n,a,b],[],and(impl(A(n,a,b),A(n,b,a)),impl(A(n,b,a),A(n,a,b))),both(intro(apply('scope_div_pair_swap',[n,a,b],['hyp'])),intro(apply('scope_div_pair_swap',[n,b,a],['hyp']))));
lemma('scope_div_pair_image',[n,b],[],and(impl(Img(n,b),M(n,b)),impl(M(n,b),Img(n,b))),both(intro(obtain(a,T(n,a,b),'hyp',mp(Snd(n,b),left(impl(M(n,b),Snd(n,b)),use('scope_div_pair_snd',n,b)),witness(a,apply('scope_div_pair_from_right',[n,a,b],['hyp']))))),intro(obtain(a,A(n,a,b),mp(M(n,b),right(impl(Snd(n,b),M(n,b)),use('scope_div_pair_snd',n,b)),'hyp'),witness(a,apply('scope_div_pair_to_right',[n,a,b],['hyp']))))));
const ids=['scope_div_ext_bounds','scope_div_ext_active','scope_div_pair_right_iff','scope_div_pair_left_iff','scope_div_pair_fst','scope_div_pair_snd','scope_div_pair_swap_iff','scope_div_pair_image'];const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};function pack(xs){return xs.length===1?xs[0]:both(xs[0],pack(xs.slice(1)))};
lemma('scope_div_pair_bundle',[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))));
import{prover,saveResult,installReplayArtifacts}from '../../tools/prover.mjs';import fs from 'node:fs';import path from 'node:path';const w=prover([]);try{const proof=request('scope_div_pair_bundle'),task=[...proof.slice(0,2),'?'];const r=await w.verify(task,proof,{retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(x=>({reason:x.reason,path:x.path,goal:x.goal}))).slice(0,5000));process.exitCode=1}else{const o=path.resolve('.work/nat-divisor-quot128/evidence/scope_div_pair_bundle');fs.mkdirSync(path.dirname(o),{recursive:true});saveResult(r,o);installReplayArtifacts(r,o);console.log('VERIFIED',o)}}finally{await w.close()}

