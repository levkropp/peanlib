// Natural antidiagonal lists as finite indexed pairs (i,n-i), with ordinary
// PA subtraction graphs and the built-in injective natural pair code.
import '../tools/proofs.mjs'
import {vars,s,add,eq,lt,le,neg,imp,and,all,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,spec,lemma,apply,use,have,cases,absurd,request,lower,every,impl,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,ltLe,leLt,weaken,conflict,convert,change,notLe,notLt,plusLt,eqLE,unsucc,succLe} from '../tools/order.mjs'
import {sub} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {linearScript} from '../tools/linear-search.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [n,i,j,x,y,z,h]=vars('n i j x y z h')
const S=(n,i,y)=>sub(n,i,y), addEq=(n,i,y)=>eq(add(i,y),n), P=(i,y)=>['pair',i,y]
const subAdd=(n,i,y,p)=>apply('sub_add_cancel',[n,i,y],['hyp',p])
function linear(id,xs,hs,G){const r=linearScript(lower(every(xs,impl(...hs,G))));assert.ok(r.proof,id+' '+r.reason);let proof=r.proof;for(let k=0;k<xs.length+hs.length;k++)proof=proof[1];return lemma(id,xs,hs,G,proof)}
linear('anti_sum_zero',[n,x,y],[eq(add(x,y),n),le(n,x)],eq(y,0))
linear('anti_equal_shift',[n,i,y,z],[addEq(n,i,y),addEq(s(n),s(i),z)],eq(z,y))
linear('anti_incr_y',[n,i,y,z],[addEq(n,i,y),addEq(s(n),i,z)],eq(z,s(y)))
linear('anti_double_shift',[n,i,y,z],[addEq(n,i,y),addEq(s(s(n)),s(i),z)],eq(z,s(y)))
linear('anti_rev_sub',[n,i,j,z],[addEq(n,i,j),addEq(n,j,z)],eq(z,i))
const mem=and(lt(x,s(n)),S(n,x,y)),sum=eq(add(x,y),n)
lemma('scope_anti_mem',[n,x,y],[],and(imp(mem,sum),imp(sum,mem)),both(
  intro(unpack([lt(x,s(n)),S(n,x,y)],'hyp',subAdd(n,x,y,unsucc(x,n)))),
  intro(both(succLe(x,n,witness(y,'hyp')),both(intro('hyp'),intro(apply('anti_sum_zero',[n,x,y])))))))
lemma('scope_anti_zero',[i,y],[lt(i,1),S(0,i,y)],and(eq(i,0),eq(y,0)),both(apply('rp_zero_equal',[i],[unsucc(i,0)]),apply('sub_eq_zero',[0,i,y],['hyp',zero(i)])))
lemma('scope_anti_nodup',[n,i,j,y,z],[lt(i,s(n)),lt(j,s(n)),S(n,i,y),S(n,j,z),eq(P(i,y),P(j,z))],eq(i,j),left(eq(y,z),mp(eq(P(i,y),P(j,z)),use('pair_inj',i,y,j,z))))
const live=lt(i,s(n)), old=S(n,i,y), common=[live,old]
const head1=all(h,imp(S(s(n),0,h),eq(h,s(n))))
const tail1=impl(...common,S(s(n),s(i),z),eq(z,y))
const tail1proof=intros(3,have(addEq(n,i,y),subAdd(n,i,y,unsucc(i,n)),have(addEq(s(n),s(i),z),subAdd(s(n),s(i),z,'hyp'),apply('anti_equal_shift',[n,i,y,z]))))
lemma('scope_anti_succ',[n,i,y,z],[],and(head1,tail1),both(gen(h,intro(apply('sub_zero',[s(n),h]))),tail1proof))
const end1=all(h,imp(S(s(n),s(n),h),eq(h,0)))
const tail2=impl(...common,S(s(n),i,z),eq(z,s(y)))
const tail2proof=intros(3,have(addEq(n,i,y),subAdd(n,i,y,unsucc(i,n)),have(addEq(s(n),i,z),subAdd(s(n),i,z,weaken(i,s(n))),apply('anti_incr_y',[n,i,y,z]))))
lemma('scope_anti_succ_right',[n,i,y,z],[],and(end1,tail2),both(gen(h,intro(apply('sub_self',[s(n),h]))),tail2proof))
const head2=all(h,imp(S(s(s(n)),0,h),eq(h,s(s(n))))), end2=all(h,imp(S(s(s(n)),s(s(n)),h),eq(h,0)))
const tail3=impl(...common,S(s(s(n)),s(i),z),eq(z,s(y)))
const tail3proof=intros(3,have(addEq(n,i,y),subAdd(n,i,y,unsucc(i,n)),have(addEq(s(s(n)),s(i),z),subAdd(s(s(n)),s(i),z,trans(s(i),s(n),s(s(n)),'hyp',use('le_succ',s(n)))),apply('anti_double_shift',[n,i,y,z]))))
lemma('scope_anti_succ_both',[n,i,y,z],[],and(head2,and(end2,tail3)),both(gen(h,intro(apply('sub_zero',[s(s(n)),h]))),both(gen(h,intro(apply('sub_self',[s(s(n)),h]))),tail3proof)))
const rev0=apply('sub_le',[n,i,j])
lemma('scope_anti_swap',[n,i,j,z],[live,S(n,i,j),S(n,j,z)],eq(z,i),have(addEq(n,i,j),subAdd(n,i,j,unsucc(i,n)),have(addEq(n,j,z),subAdd(n,j,z,rev0),apply('anti_rev_sub',[n,i,j,z]))))
// The number of live indices of a graph is uniquely determined by its domain.
// This is a nontrivial PA extent theorem, not a reflexive length equality.
const [l]=vars('length')
const dom=i=>and(imp(lt(i,l),le(i,n)),imp(le(i,n),lt(i,l)))
const at=t=>spec(i,dom(i),t)
const below=mp(le(n,n),right(imp(lt(n,l),le(n,n)),at(n)),refl(n))
const above=['dne',intro(conflict(n,n,mp(lt(s(n),l),left(imp(le(s(n),n),lt(s(n),l)),at(s(n))),notLe(l,s(n))),refl(n)))]
lemma('scope_anti_length',[n,l],[all(i,dom(i))],eq(l,s(n)),eqLE(l,s(n),above,below))
const ids=['scope_anti_mem','scope_anti_zero','scope_anti_nodup','scope_anti_succ','scope_anti_succ_right','scope_anti_succ_both','scope_anti_swap','scope_anti_length']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)

