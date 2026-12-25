// Interval transformations: length and ordered index correspondence, not
// mere set membership. The formulas include the relevant subtraction graphs.
import '../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,and,all,ex,gen,gens,intro,intros,mp,both,left,right,obtain,witness,via,sym,rw,lemma,apply,use,have,cases,absurd,request,lower,every,impl,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,ltLe,leLt,weaken,conflict,convert,change,notLe,notLt,plusLt,eqLE} from '../tools/order.mjs'
import {sub} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {linearScript} from '../tools/linear-search.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,c,d,e,f,k,i,j,p,m,n]=vars('a b c d e f k i j p m n')
const S=(a,b,d)=>sub(b,a,d)
const subAdd=(a,b,d,q)=>apply('sub_add_cancel',[b,a,d],['hyp',q])
const subZero=(a,b,d,q)=>apply('sub_eq_zero',[b,a,d],['hyp',q])
function linear(id,xs,hs,G){const r=linearScript(lower(every(xs,impl(...hs,G))));assert.ok(r.proof,id+' '+r.reason);let proof=r.proof;for(let k=0;k<xs.length+hs.length;k++)proof=proof[1];return lemma(id,xs,hs,G,proof)}
linear('it_offset_le',[a,b,k],[le(a,b)],le(add(a,k),add(b,k)))
linear('it_append_len',[a,b,c,d,e,f],[eq(add(a,d),b),eq(add(b,e),c),eq(add(a,f),c)],eq(add(d,e),f))
linear('it_succ_len',[a,b,d,e],[eq(add(a,d),b),eq(add(a,e),s(b))],eq(s(d),e))
linear('it_cons_len',[a,b,d,e],[eq(add(a,d),b),eq(add(s(a),e),b)],eq(d,s(e)))
linear('it_pred_len',[m,p,d],[eq(add(1,p),m),eq(add(p,d),m)],eq(d,1))
linear('it_shift_len',[a,b,d,e,k],[eq(add(a,d),b),eq(add(add(a,k),e),add(b,k))],eq(d,e))
linear('it_subshift_len',[a,b,d,e,k,p,m],[eq(add(k,p),a),eq(add(k,m),b),eq(add(a,d),b),eq(add(p,e),m)],eq(d,e))
linear('it_subshift_cancel',[a,b,k,p,m],[eq(add(k,p),a),eq(add(k,m),b),le(b,a)],le(m,p))
linear('it_subshift_order',[a,b,k,p,m],[eq(add(k,p),a),eq(add(k,m),b),le(a,b)],le(p,m))
linear('it_sub_index',[a,k,p,i,j],[eq(add(k,p),a),eq(add(k,j),add(a,i))],eq(j,add(p,i)))
linear('it_sub_index_le',[a,i,k],[le(k,a)],le(k,add(a,i)))
const A=eq(add(a,d),b), B=eq(add(b,e),c), C=eq(add(a,f),c)
const appendLen=have(A,subAdd(a,b,d),have(B,subAdd(b,c,e),have(C,subAdd(a,c,f,trans(a,b,c)),apply('it_append_len',[a,b,c,d,e,f]))))
lemma('scope_ico_append',[a,b,c,d,e,f],[S(a,b,d),S(b,c,e),S(a,c,f),le(a,b),le(b,c)],and(eq(add(d,e),f),all(j,imp(lt(j,e),eq(add(b,j),add(a,add(d,j)))))),
  both(appendLen,gen(j,intro(rw(b,add(a,d),sym(subAdd(a,b,d)))))))
lemma('scope_ico_succ_top',[a,b,d,e],[S(a,b,d),S(a,s(b),e),le(a,b)],and(eq(s(d),e),A),
  have(A,subAdd(a,b,d),have(eq(add(a,e),s(b)),subAdd(a,s(b),e,trans(a,b,s(b),'hyp',use('le_succ',b))),both(apply('it_succ_len',[a,b,d,e]),'hyp'))))
lemma('scope_ico_eq_cons',[a,b,d,e],[S(a,b,d),S(s(a),b,e),lt(a,b)],and(eq(d,s(e)),all(i,imp(lt(i,e),eq(add(s(a),i),add(a,s(i)))))),
  both(have(A,subAdd(a,b,d,weaken(a,b)),have(eq(add(s(a),e),b),subAdd(s(a),b,e),apply('it_cons_len',[a,b,d,e]))),gen(i,intro('ring'))))
lemma('scope_ico_pred_singleton',[m,p,d],[S(1,m,p),S(p,m,d),lt(0,m)],eq(d,1),
  have(eq(add(1,p),m),subAdd(1,m,p),have(le(p,m),apply('sub_le',[m,1,p]),have(eq(add(p,d),m),subAdd(p,m,d),apply('it_pred_len',[m,p,d])))))
const shiftedA=add(a,k),shiftedB=add(b,k)
const mapAddLen=cases(eq(d,e),le(b,a),via(0,subZero(a,b,d),sym(subZero(shiftedA,shiftedB,e,apply('it_offset_le',[b,a,k])))),
  have(le(a,b),weaken(a,b,notLe(b,a)),have(A,subAdd(a,b,d),have(eq(add(shiftedA,e),shiftedB),subAdd(shiftedA,shiftedB,e,apply('it_offset_le',[a,b,k])),apply('it_shift_len',[a,b,d,e,k])))))
lemma('scope_ico_map_add',[a,b,k,d,e],[S(a,b,d),S(shiftedA,shiftedB,e)],and(eq(d,e),all(i,imp(lt(i,d),eq(add(k,add(a,i)),add(shiftedA,i))))),both(mapAddLen,gen(i,intro('ring'))))
const leAB=le(a,b), PA=eq(add(k,p),a), PB=eq(add(k,m),b)
const shiftedSubLen=cases(eq(d,e),le(b,a),
  have(eq(d,0),subZero(a,b,d),cases(eq(d,e),le(k,b),have(PB,subAdd(k,b,m),via(0,'hyp',sym(subZero(p,m,e,apply('it_subshift_cancel',[a,b,k,p,m]))))),
    have(eq(m,0),subZero(k,b,m,weaken(b,k,notLe(k,b))),via(0,'hyp',sym(subZero(p,m,e,change(t=>le(t,p),0,m,sym(),zero(p)))))))),
  have(leAB,weaken(a,b,notLe(b,a)),have(le(k,b),trans(k,a,b),have(PB,subAdd(k,b,m),have(A,subAdd(a,b,d),
    have(eq(add(p,e),m),subAdd(p,m,e,apply('it_subshift_order',[a,b,k,p,m])),apply('it_subshift_len',[a,b,d,e,k,p,m])))))))
const idx=gen(i,intro(gen(j,intro(have(eq(add(k,j),add(a,i)),subAdd(k,add(a,i),j,apply('it_sub_index_le',[a,i,k])),apply('it_sub_index',[a,k,p,i,j]))))))
lemma('scope_ico_map_sub',[a,b,k,d,e,p,m],[S(a,b,d),S(k,a,p),S(k,b,m),S(p,m,e),le(k,a)],and(eq(d,e),all(i,imp(lt(i,d),all(j,imp(S(k,add(a,i),j),eq(j,add(p,i))))))),have(PA,subAdd(k,a,p),both(shiftedSubLen,idx)))
lemma('scope_ico_zero_bot',[b,d],[S(0,b,d)],eq(d,b),apply('sub_zero',[b,d]))
lemma('scope_range_zero_step',[a,d,i],[lt(i,d)],eq(add(a,mul(0,i)),a),'ring')
lemma('scope_range_one_step',[a,d,i],[lt(i,d)],eq(add(a,mul(1,i)),add(a,i)),'ring')
lemma('scope_range_left_le',[a,d,k,i],[lt(i,d)],le(a,add(a,mul(k,i))),witness(mul(k,i),'rfl'))
lemma('scope_ico_chain_succ',[a,d,i],[lt(s(i),d)],eq(add(a,s(i)),s(add(a,i))),'ring')
const ids=['scope_ico_append','scope_ico_succ_top','scope_ico_eq_cons','scope_ico_pred_singleton','scope_ico_map_add','scope_ico_map_sub','scope_ico_zero_bot','scope_range_zero_step','scope_range_one_step','scope_range_left_le','scope_ico_chain_succ']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)

