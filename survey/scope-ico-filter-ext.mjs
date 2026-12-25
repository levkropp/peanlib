// Exact filter equality is proved by arithmetic membership equivalence and
// an independently constructed ascending-list extensionality theorem.
import '../tools/proofs.mjs'
import {vars,s,add,eq,lt,le,neg,imp,and,all,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,cases,absurd,request,lower,every,impl,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,ltLe,leLt,weaken,conflict,convert,change,notLe,notLt,plusLt,eqLE,unsucc} from '../tools/order.mjs'
import {sub,minimum,maximum} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {linearScript} from '../tools/linear-search.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,d,e,c,r,x,i,j]=vars('a b d e c r x i j')
const S=(a,b,d)=>sub(b,a,d), M=(a,d,x)=>{const [i]=vars('index');return ex(i,and(lt(i,d),eq(x,add(a,i))))}
const Q=S(a,b,d), R=M(a,d,x), B=and(le(a,x),lt(x,b))
function linear(id,xs,hs,G){const r=linearScript(lower(every(xs,impl(...hs,G))));assert.ok(r.proof,id+' '+r.reason);let proof=r.proof;for(let k=0;k<xs.length+hs.length;k++)proof=proof[1];return lemma(id,xs,hs,G,proof)}
linear('fc_add_lt',[a,i,j],[lt(i,j)],lt(add(a,i),add(a,j)))
linear('fc_add_bound',[a,i],[],le(a,add(a,i)))
linear('fc_add_cancel_lt',[a,i,j],[lt(add(a,i),add(a,j))],lt(i,j))
const ad=eq(add(a,d),b), ai=eq(x,add(a,i)), bound=lt(i,d)
const assertLe=change(t=>le(a,t),add(a,i),x,sym(),apply('fc_add_bound',[a,i]))
const assertLt=change(t=>lt(x,t),add(a,d),b,'hyp',change(t=>lt(t,add(a,d)),add(a,i),x,sym(),apply('fc_add_lt',[a,i,d])))
const fwd=cases(B,le(b,a),absurd(conflict(i,0,change(t=>lt(i,t),d,0,apply('sub_eq_zero',[b,a,d]),'hyp'),zero(i))),have(ad,apply('sub_add_cancel',[b,a,d],['hyp',weaken(a,b,notLe(b,a))]),both(assertLe,assertLt)))
lemma('fc_membership_bounds',[a,b,d,x],[Q,R],B,
  obtain(i,and(bound,ai),'hyp',have(bound,left(ai),have(ai,right(bound),fwd))))
const ineq=change(t=>lt(add(a,i),t),b,add(a,d),sym(),change(t=>lt(t,b),x,add(a,i),sym(),'hyp'))
lemma('fc_bounds_membership',[a,b,d,x],[Q,le(a,x),lt(x,b)],R,
  have(ad,apply('sub_add_cancel',[b,a,d],['hyp',weaken(a,b,leLt(a,x,b))]),gap(i,a,x,witness(i,both(apply('fc_add_cancel_lt',[a,i,d],[ineq]),sym())))))
const lo=(a,b,d,x,proof)=>left(lt(x,b),apply('fc_membership_bounds',[a,b,d,x],['hyp',proof]))
const hi=(a,b,d,x,proof)=>right(le(a,x),apply('fc_membership_bounds',[a,b,d,x],['hyp',proof]))
const mem=(a,b,d,x,p,q)=>apply('fc_bounds_membership',[a,b,d,x],['hyp',p,q])
const ltIn=and(R,lt(x,c)), leIn=and(R,le(c,x))
const mLt=M(a,e,x), mLe=M(c,e,x)
lemma('scope_ico_filter_lt_of_ge',[a,b,c,d,e,x],[Q,S(a,c,e),le(c,b)],and(imp(ltIn,mLt),imp(mLt,ltIn)),both(
  intro(unpack([R,lt(x,c)],'hyp',mem(a,c,e,x,lo(a,b,d,x)))),
  intro(both(mem(a,b,d,x,lo(a,c,e,x),ltLe(x,c,b,hi(a,c,e,x))),hi(a,c,e,x)))))
lemma('scope_ico_filter_le_of_le',[a,b,c,d,e,x],[Q,S(c,b,e),le(a,c)],and(imp(leIn,mLe),imp(mLe,leIn)),both(
  intro(unpack([R,le(c,x)],'hyp',mem(c,b,e,x,'hyp',hi(a,b,d,x)))),
  intro(both(mem(a,b,d,x,trans(a,c,x,'hyp',lo(c,b,e,x)),hi(c,b,e,x)),lo(c,b,e,x)))))
const minG=minimum(b,c,r), maxG=maximum(a,c,r)
const minA=and(lt(x,b),lt(x,c)), maxA=and(le(a,x),le(c,x))
const minPickL=apply('min_of_le',[b,c,r]),minPickR=apply('min_of_ge',[b,c,r],['hyp',opposite2(b,c)])
function opposite2(a,b){return weaken(b,a,notLe(a,b))}
const maxPickL=apply('max_of_le',[a,c,r]),maxPickR=apply('max_of_ge',[a,c,r],['hyp',opposite2(a,c)])
lemma('fc_min_lt',[b,c,r,x],[minG],and(imp(lt(x,r),minA),imp(minA,lt(x,r))),cases(and(imp(lt(x,r),minA),imp(minA,lt(x,r))),le(b,c),
  have(eq(r,b),minPickL,both(intro(have(lt(x,b),change(t=>lt(x,t),r,b,'hyp','hyp'),both('hyp',ltLe(x,b,c)))),intro(change(t=>lt(x,t),b,r,sym(),left(lt(x,c)))))),
  have(eq(r,c),minPickR,both(intro(have(lt(x,c),change(t=>lt(x,t),r,c,'hyp','hyp'),both(ltLe(x,c,b,'hyp',opposite2(b,c)),'hyp'))),intro(change(t=>lt(x,t),c,r,sym(),right(lt(x,b))))))))
lemma('fc_max_le',[a,c,r,x],[maxG],and(imp(le(r,x),maxA),imp(maxA,le(r,x))),cases(and(imp(le(r,x),maxA),imp(maxA,le(r,x))),le(a,c),
  have(eq(r,c),maxPickL,both(intro(have(le(c,x),change(t=>le(t,x),r,c,'hyp','hyp'),both(trans(a,c,x),'hyp'))),intro(change(t=>le(t,x),c,r,sym(),right(le(a,x)))))),
  have(eq(r,a),maxPickR,both(intro(have(le(a,x),change(t=>le(t,x),r,a,'hyp','hyp'),both('hyp',trans(c,a,x,opposite2(a,c))))),intro(change(t=>le(t,x),a,r,sym(),left(le(c,x))))))))
const minF=left(imp(minA,lt(x,r)),apply('fc_min_lt',[b,c,r,x])), minR=right(imp(lt(x,r),minA),apply('fc_min_lt',[b,c,r,x]))
const maxF=left(imp(maxA,le(r,x)),apply('fc_max_le',[a,c,r,x])), maxR=right(imp(le(r,x),maxA),apply('fc_max_le',[a,c,r,x]))
lemma('scope_ico_filter_lt_min',[a,b,c,d,e,r,x],[Q,minG,S(a,r,e)],and(imp(ltIn,M(a,e,x)),imp(M(a,e,x),ltIn)),both(
  intro(unpack([R,lt(x,c)],'hyp',mem(a,r,e,x,lo(a,b,d,x),mp(minA,minR,both(hi(a,b,d,x),'hyp'))))),
  intro(have(minA,mp(lt(x,r),minF,hi(a,r,e,x)),unpack([lt(x,b),lt(x,c)],'hyp',both(mem(a,b,d,x,lo(a,r,e,x),'hyp'),'hyp'))))))
lemma('scope_ico_filter_le_max',[a,b,c,d,e,r,x],[Q,maxG,S(r,b,e)],and(imp(leIn,M(r,e,x)),imp(M(r,e,x),leIn)),both(
  intro(unpack([R,le(c,x)],'hyp',mem(r,b,e,x,mp(maxA,maxR,both(lo(a,b,d,x),'hyp')),hi(a,b,d,x)))),
  intro(have(maxA,mp(le(r,x),maxF,lo(r,b,e,x)),unpack([le(a,x),le(c,x)],'hyp',both(mem(a,b,d,x,'hyp',hi(r,b,e,x)),'hyp'))))))
const ltSucc=and(R,lt(x,s(a))),leBot=and(R,le(x,a)),xa=eq(x,a)
lemma('scope_ico_filter_lt_single',[a,b,d,x],[Q,lt(a,b)],and(imp(ltSucc,xa),imp(xa,ltSucc)),both(
  intro(unpack([R,lt(x,s(a))],'hyp',eqLE(x,a,unsucc(x,a),lo(a,b,d,x)))),
  intro(both(mem(a,b,d,x,fromEq(a,x,sym()),change(t=>lt(t,b),a,x,sym(),'hyp')),change(t=>lt(t,s(a)),a,x,sym(),use('le_refl',s(a)))))))
lemma('scope_ico_filter_le_single',[a,b,d,x],[Q,lt(a,b)],and(imp(leBot,xa),imp(xa,leBot)),both(
  intro(unpack([R,le(x,a)],'hyp',eqLE(x,a,'hyp',lo(a,b,d,x)))),
  intro(both(mem(a,b,d,x,fromEq(a,x,sym()),change(t=>lt(t,b),a,x,sym(),'hyp')),fromEq(x,a,'hyp')))))
lemma('scope_ico_bag_inter',[a,b,c,d,e,x],[Q,S(b,c,e),R,M(b,e,x)],'bot',conflict(x,b,hi(a,b,d,x),lo(b,c,e,x)))
const ids=['scope_ico_filter_lt_of_ge','scope_ico_filter_le_of_le','scope_ico_filter_lt_min','scope_ico_filter_le_max','scope_ico_filter_lt_single','scope_ico_filter_le_single','scope_ico_bag_inter']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)
