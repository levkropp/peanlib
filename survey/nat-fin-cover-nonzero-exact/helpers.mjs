import '../../tools/proofs.mjs';import {entries,vars,s,add,eq,lt,le,neg,imp,conj,every,impl,intro,lemma,use,apply,both,mp,via,sym} from '../../tools/calculus.mjs';import {sub as S} from '../../tools/graphs.mjs';import {subEq} from '../../tools/truncated.mjs';import {refl,zero,fromEq,strict,notLt,eqLE,convert,conflict,posSucc} from '../../tools/order.mjs';
const [a,b,c,n,j]=vars('coverA coverB coverC coverN coverJ');
lemma('scope_fin_cover_gap',[a,b],[lt(a,b),neg(lt(s(a),b))],eq(s(a),b),eqLE(s(a),b,'hyp',notLt(s(a),b)));
lemma('scope_fin_cover_no_between',[a,b,c],[eq(s(a),b),lt(a,c)],neg(lt(c,b)),intro(conflict(c,b,'hyp',convert(b,c,s(a),c,'hyp',sym()))));
lemma('scope_forall_nz_pred',[n,j],[neg(eq(n,0)),S(n,1,j)],eq(s(j),n),via(add(1,j),'ring',subEq(n,1,j,strict(0,n,zero(n),intro(mp(eq(n,0),'hyp',sym()))))));
lemma('scope_forall_succ_nz',[n],[],neg(eq(s(n),0)),intro(conflict(0,s(n),posSucc(n),fromEq(s(n),0))));
const labs=['scope_fin_cover_gap','scope_fin_cover_no_between','scope_forall_nz_pred','scope_forall_succ_nz'];const f=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_fin_cover_bundle',[],[],conj(...labs.map(f)),labs.map(id=>use(id)).reduceRight((b,a)=>both(a,b)));export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);
