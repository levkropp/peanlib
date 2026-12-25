// Interval-list filtering and disjointness in PA.  Each finite sequence is
// its arithmetic length graph together with the live value at each index.
import '../tools/proofs.mjs'
import {vars,s,add,eq,lt,le,neg,imp,and,all,ex,gen,gens,intro,intros,mp,both,left,right,obtain,witness,via,sym,lemma,apply,use,have,cases,absurd,request,lower,every,impl,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,ltLe,leLt,weaken,conflict,convert,change,notLe,notLt,plusLt,eqLE} from '../tools/order.mjs'
import {sub} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {linearScript} from '../tools/linear-search.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,d,e,c,x,i,j]=vars('a b d e c x i j')
const S=(a,b,d)=>sub(b,a,d), M=(a,d,x)=>{const [i]=vars('index');return ex(i,and(lt(i,d),eq(x,add(a,i))))}
const Q=S(a,b,d), R=M(a,d,x), B=and(le(a,x),lt(x,b))
function linear(id,xs,hs,G){const r=linearScript(lower(every(xs,impl(...hs,G))));assert.ok(r.proof,id+' '+r.reason);let proof=r.proof;for(let k=0;k<xs.length+hs.length;k++)proof=proof[1];return lemma(id,xs,hs,G,proof)}
linear('fl_add_lt',[a,i,j],[lt(i,j)],lt(add(a,i),add(a,j)))
linear('fl_add_bound',[a,i],[],le(a,add(a,i)))
linear('fl_add_cancel_lt',[a,i,j],[lt(add(a,i),add(a,j))],lt(i,j))
const ad=eq(add(a,d),b), ai=eq(x,add(a,i)), bound=lt(i,d)
const assertLe=change(t=>le(a,t),add(a,i),x,sym(),apply('fl_add_bound',[a,i]))
const assertLt=change(t=>lt(x,t),add(a,d),b,'hyp',change(t=>lt(t,add(a,d)),add(a,i),x,sym(),apply('fl_add_lt',[a,i,d])))
const fwd=cases(B,le(b,a),absurd(conflict(i,0,change(t=>lt(i,t),d,0,apply('sub_eq_zero',[b,a,d]),'hyp'),zero(i))),have(ad,apply('sub_add_cancel',[b,a,d],['hyp',weaken(a,b,notLe(b,a))]),both(assertLe,assertLt)))
lemma('fl_membership_bounds',[a,b,d,x],[Q,R],B,
  obtain(i,and(bound,ai),'hyp',have(bound,left(ai),have(ai,right(bound),fwd))))
const G=lt(add(a,i),add(a,d))
const ineq=change(t=>lt(add(a,i),t),b,add(a,d),sym(),change(t=>lt(t,b),x,add(a,i),sym(),'hyp'))
lemma('fl_bounds_membership',[a,b,d,x],[Q,le(a,x),lt(x,b)],R,
  have(ad,apply('sub_add_cancel',[b,a,d],['hyp',weaken(a,b,leLt(a,x,b))]),gap(i,a,x,witness(i,both(apply('fl_add_cancel_lt',[a,i,d],[ineq]),sym())))))
const hs=[Q,R]
const unpackB=(f)=>have(B,apply('fl_membership_bounds',[a,b,d,x]),have(le(a,x),left(lt(x,b)),have(lt(x,b),right(le(a,x)),f)))
lemma('scope_ico_filter_lt_top',[a,b,d,c,x],[...hs,le(b,c)],lt(x,c),unpackB(ltLe(x,b,c)))
lemma('scope_ico_filter_lt_bot',[a,b,d,c,x],[...hs,le(c,a)],neg(lt(x,c)),unpackB(intro(conflict(x,c,'hyp',trans(c,a,x)))))
lemma('scope_ico_filter_le_bot',[a,b,d,c,x],[...hs,le(c,a)],le(c,x),unpackB(trans(c,a,x)))
lemma('scope_ico_filter_le_top',[a,b,d,c,x],[...hs,le(b,c)],neg(le(c,x)),unpackB(intro(conflict(x,b,'hyp',trans(b,c,x)))))
lemma('scope_ico_inter_separate',[a,b,c,d,e,x],[Q,S(b,c,e),R,M(b,e,x)],'bot',
  unpackB(conflict(x,b,'hyp',left(lt(x,c),apply('fl_membership_bounds',[b,c,e,x])))))
lemma('scope_ico_trichotomy',[a,b,d,x],[Q,neg(lt(x,a)),neg(le(b,x))],R,
  apply('fl_bounds_membership',[a,b,d,x],['hyp',notLt(x,a),notLe(b,x)]))
const ids=['scope_ico_filter_lt_top','scope_ico_filter_lt_bot','scope_ico_filter_le_bot','scope_ico_filter_le_top','scope_ico_inter_separate','scope_ico_trichotomy']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)
