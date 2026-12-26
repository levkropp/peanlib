import '../../tools/proofs.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,and,imp,impl,every,all,exists,conj,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,witnesses,absurd} from '../../tools/calculus.mjs';
import {refl,weaken,zero,fromEq,strict,change,posSucc,ne,conflict,plus,posMul,unsucc,trans,eqLE,ltLe,posPred,notLe,notLt,leLt,cancel,convert,plusLt,cancelLt,succLe,prev} from '../../tools/order.mjs';
import {either} from '../../tools/sequence.mjs';import {addCan,iff,pos} from '../../tools/divisibility.mjs';import {nonzero} from '../../tools/prime.mjs';
const [a,b,c,x,y,i]=vars('leftTag rightTag addTag leftValue rightValue i');const rule=(a,b,c)=>{let [x,y]=vars('leftValue rightValue');return every([x,y],impl(eq(a,s(x)),eq(b,s(y)),eq(c,s(add(x,y)))))};
export const botAdd=(a,b,c)=>conj(imp(eq(a,0),eq(c,0)),imp(eq(b,0),eq(c,0)),rule(a,b,c));
const zeroA=mp(eq(a,0),left(and(imp(eq(b,0),eq(c,0)),rule(a,b,c))),'hyp');const zeroB=mp(eq(b,0),left(rule(a,b,c),right(imp(eq(a,0),eq(c,0)))),'hyp');
const posAdd=(x,y,ps=[])=>{let [u,v]=vars('addValueX addValueY');return invoke([u,v],[eq(a,s(u)),eq(b,s(v))],eq(c,s(add(u,v))),[x,y],ps,right(imp(eq(b,0),eq(c,0)),right(imp(eq(a,0),eq(c,0)))))};
const plusEq=via(add(s(x),s(y)),via(add(s(x),b),congr(i,add(i,b),a,s(x)),congr(i,add(s(x),i),b,s(y))),s(s(add(x,y))),'ring',congr(i,s(i),s(add(x,y)),c,sym(posAdd(x,y))));
lemma('scope_withbot_add_sum',[a,b,c],[botAdd(a,b,c),neg(eq(a,0)),neg(eq(b,0))],eq(add(a,b),s(c)),obtain(x,eq(a,s(x)),prev(a),obtain(y,eq(b,s(y)),prev(b),plusEq)));
const disj=xs=>xs.reduceRight((b,a)=>either(a,b));const introOr=(xs,j,p)=>xs.length===1?p:j===0?intro(absurd(mp(xs[0],'hyp',p))):intro(introOr(xs.slice(1),j-1,p));
function elimOr(xs,goal,fn,h='hyp',base=0){if(xs.length===1)return fn(base,h);return cases(goal,xs[0],fn(base,'hyp'),elimOr(xs.slice(1),goal,fn,mp(neg(xs[0]),h,'hyp'),base+1))}
for(let t=0;t<=3;t++){
 const target=s(t),sum=s(target);const vals=Array.from({length:t+1},(_,i)=>and(eq(a,i+1),eq(b,t+1-i))),alt=disj(vals);
 const aNz=intro(mp(eq(0,target),ne(0,target,posSucc(t)),via(c,sym(zeroA),'hyp')));
 const bNz=intro(mp(eq(0,target),ne(0,target,posSucc(t)),via(c,sym(zeroB),'hyp')));
 const sumEq=via(s(c),apply('scope_withbot_add_sum',[a,b,c]),congr(i,s(i),c,target,'hyp'));
 const aLe=unsucc(a,t+1,convert(s(a),s(target),s(add(0,a)),add(b,a),plusLt(0,b,a,a,pos(b),refl(a)),'ring',via(add(a,b),'ring',sumEq)));
 const atI=i=>{let j=t+2-i;let bEq=addCan(b,j,i,via(add(a,b),congr(x,add(x,b),i,a,sym()),sum,sumEq,'ring'));return introOr(vals,i-1,both('hyp',bEq))};
 function exhaustive(i){if(i===t+1)return have(eq(a,i),eqLE(a,i,aLe,'hyp'),atI(i));return cases(alt,eq(a,i),atI(i),have(le(s(i),a),strict(i,a,'hyp',intro(mp(eq(a,i),'hyp',sym()))),exhaustive(i+1)))}
 const leftProof=intro(have(neg(eq(a,0)),aNz,have(neg(eq(b,0)),bNz,have(le(1,a),pos(a),exhaustive(1)))));
 const rightProof=intro(elimOr(vals,eq(c,target),(j,p)=>unpack([eq(a,j+1),eq(b,t+1-j)],p,via(s(add(j,t-j)),posAdd(j,t-j),'ring'))));
 lemma('scope_withbot_add_small_'+t,[a,b,c],[botAdd(a,b,c)],iff(eq(c,target),alt),both(leftProof,rightProof));
}
lemma('scope_withbot_coe_nonneg',[a],[],le(1,s(a)),witness(a,'ring'));
lemma('scope_withbot_lt_zero',[a],[],iff(lt(a,1),eq(a,0)),both(intro(eqLE(a,0,unsucc(a,0,'hyp'),zero(a))),intro(change(t=>lt(t,1),0,a,sym(),posSucc(0)))));
lemma('scope_withbot_one_le',[a],[],iff(le(2,a),lt(1,a)),both(intro('hyp'),intro('hyp')));
lemma('scope_withbot_lt_one',[a],[],iff(lt(a,2),le(a,1)),both(intro(unsucc(a,1,'hyp')),intro(succLe(a,1,'hyp'))));
const fixedZero=mp(eq(a,0),left(and(imp(eq(2,0),eq(c,0)),rule(a,2,c))),'hyp');
const fixedPositive=()=>{let [u,v]=vars('fixedAddU fixedAddV');return invoke([u,v],[eq(a,s(u)),eq(2,s(v))],eq(c,s(add(u,v))),[x,1],['hyp','ring'],right(imp(eq(2,0),eq(c,0)),right(imp(eq(a,0),eq(c,0)))))};
const matchSucc=via(s(s(x)),congr(i,s(i),a,s(x)),s(add(x,1)),'ring',sym(fixedPositive()));
const posStep=obtain(x,eq(a,s(x)),prev(a),change(t=>le(t,b),s(a),c,matchSucc,'hyp'));
lemma('scope_withbot_add_one_le',[a,b,c],[botAdd(a,2,c),lt(a,b)],le(c,b),cases(le(c,b),eq(a,0),change(t=>le(t,b),0,c,sym(fixedZero),zero(b)),posStep));
const ids=['scope_withbot_add_small_0','scope_withbot_add_small_1','scope_withbot_add_small_2','scope_withbot_add_small_3','scope_withbot_coe_nonneg','scope_withbot_lt_zero','scope_withbot_one_le','scope_withbot_lt_one','scope_withbot_add_one_le'];const form=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};const pack=xs=>xs.length===1?xs[0]:both(xs[0],pack(xs.slice(1)));lemma('scope_withbot_bundle',[],[],conj(...ids.map(form)),pack(ids.map(x=>use(x))));
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_withbot_')).map(([id,r])=>[id,r.formula,r.script]);
