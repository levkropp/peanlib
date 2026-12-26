import {helpers as old} from './helpers.mjs';
import {entries,vars,s,add,eq,lt,le,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,lemma,use,apply,have,congr,via,sym,obtain,obtainAll,witness,witnesses,unpack,invoke,induct,pack} from '../../tools/calculus.mjs';
import {sub as S} from '../../tools/graphs.mjs';import {entry} from '../../tools/sequence.mjs';import {readEntry,sameEntry} from '../../tools/entry.mjs';import {tabulate,tabulated,valid,readValid} from '../../tools/tabulate.mjs';import {refl,zero,fromEq,trans,convert,weaken,change,ltLe,leLt} from '../../tools/order.mjs';
const [a,n,z,c,d,i,j,x,y,u,w,k,q,rj,ru,rw,hx]=vars('iterA iterN iterZ iterCode iterStride iterI iterJ iterX iterY iterU iterW iterK iterQ iterRuleJ iterRuleU iterRuleW iterIHX');
for(const mode of ['succ','pred']){
 const pred=mode==='pred',id='scope_full_iterate_'+mode, P=(i,x)=>pred?S(a,i,x):eq(x,add(a,i)),R=(x,y)=>pred?S(x,1,y):eq(y,s(x)),E=(i,x)=>entry(c,d,i,x),rule=every([rj,ru,rw],impl(lt(rj,n),E(rj,ru),R(ru,rw),E(s(rj),rw))),bits=z=>[E(0,a),rule,E(n,z)],trace=z=>exists([c,d],conj(...bits(z)));
 const step=(i,x,y,d,e)=>pred?apply('scope_iterate_pred_step',[a,i,x,y],[d,e]):via(s(x),e,apply('scope_iterate_succ_step',[a,i,x],[d]));
 const baseValue=(x,d)=>pred?apply('sub_zero',[a,x],[d]):via(add(a,0),d,'ring');
 const val=(i,x,y,p,q)=>pred?apply('sub_unique',[a,i,x,y],[p,q]):via(add(a,i),p,sym(q));
 const base=(x)=>pred?obtain(w,S(a,0,w),use('sub_total',a,0),change(t=>P(0,t),w,x,via(a,baseValue(w),sym(sameEntry(c,d,0,x,a))),'hyp')):via(a,sameEntry(c,d,0,x,a),'ring');
 const inv=i=>imp(le(i,n),all(x,imp(E(i,x),P(i,x))));
 const ih=(i,u)=>invoke([hx],[E(i,hx)],P(i,hx),[u],['hyp'],mp(le(i,n),'hyp',weaken(i,n)));
 const readStep=(i,u,y,e)=>change(t=>P(s(i),t),y,x,sameEntry(c,d,s(i),y,x,invoke([rj,ru,rw],[lt(rj,n),E(rj,ru),R(ru,rw)],E(s(rj),rw),[i,u,y],['hyp','hyp',e])),step(i,u,y,ih(i,u),e));
 const advance=obtain(u,E(i,u),readEntry(c,d,i),pred?obtain(y,R(u,y),use('sub_total',u,1),readStep(i,u,y,'hyp')):readStep(i,u,s(u),'rfl'));
 lemma(id+'_invariant',[a,n,c,d],[E(0,a),rule],all(i,inv(i)),induct(i,intro(gen(x,intro(base(x)))),intro(gen(x,intro(advance)))));
 const result=invoke([x],[E(n,x)],P(n,x),[z],['hyp'],mp(le(n,n),use(id+'_invariant',a,n,c,d,n) /* special lemma takes no index */ ,refl(n)));
 // Specialize the universal conclusion explicitly, rather than using an extra use argument.
 const invAt=invoke([i],[le(i,n)],all(x,imp(E(i,x),P(i,x))),[n],[refl(n)],apply(id+'_invariant',[a,n,c,d]));
 lemma(id+'_correct',[a,n,z],[trace(z)],P(n,z),obtainAll([c,d],conj(...bits(z)),'hyp',unpack(bits(z),'hyp',invoke([x],[E(n,x)],P(n,x),[z],['hyp'],invAt))));
 // Realize all closed-form values in one beta table, then recover its actual recurrence and output.
 tabulate(id+'_tabulate',[a],P);const N=s(n),good=valid(P,c,d,N),pAt=(i,x,h='hyp')=>readValid(P,c,d,N,i,x,h,'hyp','hyp');
 const total=gen(i,intro(pred?use('sub_total',a,i):witness(add(a,i),'rfl')));
 const zeroCell=obtain(x,E(0,x),readEntry(c,d,0),change(t=>E(0,t),x,a,baseValue(x,pAt(0,x,use('rp_pos_succ',n))),'hyp'));
 const closedStep=gens([j,u,w],intros(3,obtain(q,E(s(j),q),readEntry(c,d,s(j)),change(t=>E(s(j),t),q,w,val(s(j),q,w,pAt(s(j),q,leLt(s(j),n,s(n),'hyp',refl(s(n)))),step(j,u,w,pAt(j,u,ltLe(j,n,s(n),'hyp',use('le_succ',n))),'hyp')),'hyp'))));
 const endCell=obtain(z,E(n,z),readEntry(c,d,n),witness(z,witnesses([c,d],pack(zeroCell,closedStep,'hyp'))));
 lemma(id+'_total',[a,n],[],ex(z,trace(z)),obtainAll([c,d],good,tabulated(id+'_tabulate',[a],P,N,total),endCell));
}
const labels=['scope_full_iterate_succ_correct','scope_full_iterate_succ_total','scope_full_iterate_pred_correct','scope_full_iterate_pred_total'];const f=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_full_iterate_bundle',[],[],conj(...labels.map(f)),labels.map(id=>use(id)).reduceRight((b,a)=>both(a,b)));
export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);


