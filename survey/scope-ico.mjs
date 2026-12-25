// Finite interval lists: a length d is a subtraction graph, and index i<d
// denotes the value a+i.  Every claim is a PA formula over these graphs.
import '../tools/proofs.mjs'
import {vars,s,add,eq,lt,le,neg,imp,and,all,ex,gen,gens,intro,intros,mp,both,left,right,obtain,witness,via,sym,lemma,apply,use,have,cases,absurd,request,lower,every,impl,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,ltLe,leLt,weaken,conflict,convert,change,notLe,notLt,plusLt,eqLE} from '../tools/order.mjs'
import {sub} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {linearScript} from '../tools/linear-search.mjs'
import {mkdirSync,writeFileSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,d,x,i,j]=vars('a b d x i j')
const S=sub(b,a,d), M=ex(i,and(lt(i,d),eq(x,add(a,i))))
const B=and(le(a,x),lt(x,b))
function linear(id,xs,hs,G){const r=linearScript(lower(every(xs,impl(...hs,G))));assert.ok(r.proof,id+' '+r.reason);let proof=r.proof;for(let k=0;k<xs.length+hs.length;k++)proof=proof[1];return lemma(id,xs,hs,G,proof)}
linear('scope_ico_add_lt',[a,i,j],[lt(i,j)],lt(add(a,i),add(a,j)))
linear('scope_ico_add_inj',[a,i,j],[eq(add(a,i),add(a,j))],eq(i,j))
linear('scope_ico_add_cancel_lt',[a,i,j],[lt(add(a,i),add(a,j))],lt(i,j))
linear('scope_ico_add_bound',[a,i],[],le(a,add(a,i)))
lemma('scope_ico_pairwise',[a,d,i,j],[lt(i,d),lt(j,d),lt(i,j)],lt(add(a,i),add(a,j)),apply('scope_ico_add_lt',[a,i,j]))
lemma('scope_ico_nodup',[a,d,i,j],[lt(i,d),lt(j,d),eq(add(a,i),add(a,j))],eq(i,j),apply('scope_ico_add_inj',[a,i,j]))
const ad=eq(add(a,d),b), ai=eq(x,add(a,i)), bound=lt(i,d)
const fl=change(t=>le(a,t),add(a,i),x,sym(),apply('scope_ico_add_bound',[a,i]))
const fr=change(t=>lt(x,t),add(a,d),b,'hyp',change(t=>lt(t,add(a,d)),add(a,i),x,sym(),apply('scope_ico_add_lt',[a,i,d])))
const fwdCase=cases(B,le(b,a),absurd(conflict(i,0,change(t=>lt(i,t),d,0,apply('sub_eq_zero',[b,a,d]),'hyp'),zero(i))),have(ad,apply('sub_add_cancel',[b,a,d],['hyp',weaken(a,b,notLe(b,a))]),both(fl,fr)))
const forward=intro(obtain(i,and(bound,ai),'hyp',have(bound,left(ai),have(ai,right(bound),fwdCase))))
const rlt=change(t=>lt(add(a,i),t),b,add(a,d),sym(),change(t=>lt(t,b),x,add(a,i),sym(),'hyp'))
const rgap=gap(i,a,x,witness(i,both(apply('scope_ico_add_cancel_lt',[a,i,d],[rlt]),sym())))
const reverse=intro(have(le(a,x),left(lt(x,b)),have(lt(x,b),right(le(a,x)),have(ad,apply('sub_add_cancel',[b,a,d],['hyp',weaken(a,b,leLt(a,x,b))]),rgap))))
lemma('scope_ico_mem',[a,b,d,x],[S],and(imp(M,B),imp(B,M)),both(forward,reverse))
const topMem=ex(i,and(lt(i,d),eq(b,add(a,i))))
const topBounds=and(le(a,b),lt(b,b))
const topForward=['left',imp(topBounds,topMem),apply('scope_ico_mem',[a,b,d,b])]
lemma('scope_ico_notmem_top',[a,b,d],[S],neg(topMem),intro(mp(lt(b,b),use('lt_irrefl',b),['right',le(a,b),mp(topMem,topForward)])))
lemma('scope_ico_empty_of_le',[a,b,d],[S,le(b,a)],eq(d,0),apply('sub_eq_zero',[b,a,d]))
lemma('scope_ico_self_empty',[a,d],[sub(a,a,d)],eq(d,0),apply('sub_self',[a,d]))
lemma('scope_ico_succ_singleton',[a,d],[sub(s(a),a,d)],eq(d,1),
  apply('sub_unique',[s(a),a,d,1],['hyp',both(intro('ring'),intro(absurd(conflict(a,s(a),refl(s(a)),'hyp'))))]))
lemma('scope_ico_empty_iff',[a,b,d],[S],and(imp(eq(d,0),le(b,a)),imp(le(b,a),eq(d,0))),
  both(intro(cases(le(b,a),le(b,a),'hyp',have(eq(add(a,d),b),apply('sub_add_cancel',[b,a,d],['hyp',weaken(a,b,notLe(b,a))]),
    fromEq(b,a,via(add(a,d),sym(),change(t=>eq(add(a,t),a),0,d,sym(),'ring')))))),intro(apply('sub_eq_zero',[b,a,d]))))
const ids=['scope_ico_pairwise','scope_ico_nodup','scope_ico_mem','scope_ico_notmem_top','scope_ico_empty_of_le','scope_ico_self_empty','scope_ico_succ_singleton','scope_ico_empty_iff']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{for(const id of ids.filter(id=>process.argv.length<4||process.argv.slice(3).includes(id))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue};const record=saveResult(result,join(out,id));console.log(id,record.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}



