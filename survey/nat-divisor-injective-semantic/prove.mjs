import '../../tools/proofs.mjs';import {entries,vars,s,add,mul,eq,lt,le,neg,impl,and,conj,every,all,intro,intros,mp,both,left,right,lemma,apply,use,request,witness,gen,via,rw,sym,absurd,spec,have,cases} from '../../tools/calculus.mjs';
import {refl,zero,ltLe,conflict,convert,timesLt,notLe,change,weaken} from '../../tools/order.mjs';
import {divides as dvd} from '../../tools/sequence.mjs';import {pos,dvdLE} from '../../tools/divisibility.mjs';
const [n,m,d,a,b]=vars('n m d a b');const D=(n,d)=>and(neg(eq(n,0)),dvd(d,n)),M=(n,d)=>conj(lt(0,d),le(d,n),dvd(d,n));
lemma('scope_div_ext_bounds',[n,d],[D(n,d)],M(n,d),
  have(neg(eq(n,0)),left(dvd(d,n)),have(dvd(d,n),right(neg(eq(n,0))),both(pos(d,intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),d,0,'hyp','hyp')])))),both(dvdLE(d,n),'hyp')))));
const less0=left(and(le(d,n),dvd(d,n))), bound=left(dvd(d,n),right(lt(0,d)));
const nonzeroN=intro(conflict(0,d,less0,change(t=>le(d,t),n,0,'hyp',bound)));
lemma('scope_div_ext_active',[n,d],[M(n,d)],D(n,d),both(nonzeroN,right(le(d,n),right(lt(0,d)))));
const E=(a,b,d)=>and(impl(M(a,d),M(b,d)),impl(M(b,d),M(a,d))),EqM=(a,b)=>all(d,E(a,b,d));
const own=(n)=>apply('scope_div_ext_bounds',[n,n],[both('hyp',use('divides_self',n))]);
const transfer=(a,b,direction,t)=>mp(direction?M(a,t):M(b,t),direction?left(impl(M(b,t),M(a,t)),spec(d,E(a,b,d),t)):right(impl(M(a,t),M(b,t)),spec(d,E(a,b,d),t)),own(direction?a:b));
const fromA=apply('scope_div_ext_active',[b,a],[transfer(a,b,true,a)]),fromB=apply('scope_div_ext_active',[a,b],[transfer(a,b,false,b)]);
lemma('scope_div_ext_injective',[a,b],[EqM(a,b)],eq(a,b),cases(eq(a,b),eq(a,0),cases(eq(a,b),eq(b,0),via(0,'hyp',sym()),absurd(mp(eq(a,0),left(dvd(b,a),fromB)))),cases(eq(a,b),eq(b,0),absurd(mp(eq(b,0),left(dvd(a,b),fromA))),apply('dvd_antisymm',[a,b],[right(neg(eq(b,0)),fromA),right(neg(eq(a,0)),fromB)]))));
lemma('scope_div_ext_inj',[a,b],[],and(impl(EqM(a,b),eq(a,b)),impl(eq(a,b),EqM(a,b))),both(intro(apply('scope_div_ext_injective',[a,b],['hyp'])),intro(change(t=>EqM(a,t),a,b,'hyp',gen(d,both(intro('hyp'),intro('hyp')))))));
const mn=neg(eq(m,0));const nzm = intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),m,0,'hyp','hyp')])));
const A=and(M(n,d),dvd(d,m)),B=M(m,d);
const filterForward=intro(apply('scope_div_ext_bounds',[m,d],[both(nzm,right(M(n,d)))]));
const filterReverse=intro(have(D(m,d),apply('scope_div_ext_active',[m,d],['hyp']),have(dvd(d,m),right(mn),both(apply('scope_div_ext_bounds',[n,d],[both('hyp',apply('dvd_trans',[d,m,n],['hyp','hyp']))]),'hyp'))));
lemma('scope_div_ext_filter',[n,m],[neg(eq(n,0)),dvd(m,n)],all(d,and(impl(A,B),impl(B,A))),gen(d,both(filterForward,filterReverse)));
const ids=['scope_div_ext_bounds','scope_div_ext_active','scope_div_ext_injective','scope_div_ext_inj','scope_div_ext_filter'];const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};function pack(xs){return xs.length===1?xs[0]:both(xs[0],pack(xs.slice(1)))};
lemma('scope_div_ext_bundle',[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))));
import{prover,saveResult,installReplayArtifacts}from '../../tools/prover.mjs';import fs from 'node:fs';import path from 'node:path';const w=prover([]);try{const proof=request('scope_div_ext_bundle'),task=[...proof.slice(0,2),'?'];const r=await w.verify(task,proof,{retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(x=>({reason:x.reason,path:x.path,goal:x.goal}))).slice(0,6000));process.exitCode=1}else{const o=path.resolve('.work/nat-divisor-ext127/evidence/scope_div_ext_bundle');fs.mkdirSync(path.dirname(o),{recursive:true});saveResult(r,o);installReplayArtifacts(r,o);console.log('VERIFIED',o)}}finally{await w.close()}



