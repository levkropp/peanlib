import '../../tools/proofs.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,lemma,use,apply,have,congr,via,sym,obtain,witness,cases,absurd} from '../../tools/calculus.mjs';
import {sub as S} from '../../tools/graphs.mjs';import {subEq,subZero} from '../../tools/truncated.mjs';import {refl,zero,fromEq,trans,plus,convert,weaken,strict,eqLE,notLe,notLt,conflict,ne,change,cancel} from '../../tools/order.mjs';
const [a,n,x,y,z,t]=vars('itA itN itX itY itZ itT');
const nle=weaken(n,a),nx=subEq(a,n,x,nle);
// Cancellation of the common additive term yields 1≤x in the first branch.
const xn=cancel(1,x,n,convert(add(1,n),add(x,n),s(n),a,'hyp','ring',via(add(n,x),sym(nx),'ring')));
const e1=subEq(x,1,y,xn),first=intro(via(add(n,add(1,y)),'ring',add(n,x),congr(t,add(n,t),add(1,y),x,e1),nx));
// If a≤n, both nested truncated subtractions are zero. Otherwise n<a≤n+1, so a=n+1 and x=1.
const x0=subZero(a,n,x),y0=subZero(x,1,y,convert(x,1,0,1,zero(1),x0));
const na=notLe(a,n),ae=eqLE(a,s(n),'hyp',na),nx2=subEq(a,n,x,weaken(n,a,na));
const xe=mp(eq(add(n,x),add(n,1)),use('add_left_cancel',x,1,n),via(a,nx2,s(n),ae,'ring'));
const y02=subZero(x,1,y,fromEq(x,1,xe));
lemma('scope_iterate_pred_step',[a,n,x,y],[S(a,n,x),S(x,1,y)],S(a,s(n),y),both(first,intro(cases(eq(y,0),le(a,n),y0,y02))));
lemma('scope_iterate_succ_step',[a,n,x],[eq(x,add(a,n))],eq(s(x),add(a,s(n))),via(s(add(a,n)),congr(t,s(t),x,add(a,n)),'ring'));
const labels=['scope_iterate_pred_step','scope_iterate_succ_step','sub_zero','sub_unique'];const f=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_iterate_bundle',[],[],conj(...labels.map(f)),labels.map(id=>use(id)).reduceRight((b,a)=>both(a,b)));
export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);


