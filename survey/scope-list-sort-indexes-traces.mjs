import '../tools/proofs.mjs'
import {entries,vars,s,add,eq,lt,le,neg,impl,conj,every,both,lemma,use,request,sym,witness,via} from '../tools/calculus.mjs'
import {refl,zero,eqLE,succLe,unsucc,notLt,leLt,ltLe,plus,convert,strict,trans,weaken,fromEq,cancel} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [n,m,i,j,x,y]=vars('sortLength sortOther sortIndex sortIndex2 sortComplement sortComplement2')
lemma('scope_sort_len_unique',[n,m],[le(n,m),le(m,n)],eq(n,m),eqLE(n,m,'hyp','hyp'))
lemma('scope_sort_outside',[n,i],[neg(lt(i,n))],le(n,i),notLt(i,n,'hyp'))
lemma('scope_sort_shift',[n,i],[lt(i,n)],lt(s(i),s(n)),succLe(s(i),n,'hyp'))
lemma('scope_sort_unshift',[n,i],[lt(s(i),s(n))],lt(i,n),unsucc(s(i),n,'hyp'))
lemma('scope_sort_zero',[n],[],lt(0,s(n)),succLe(0,n,zero(n)))
lemma('scope_sort_le_shift',[i,j],[le(i,j)],le(s(i),s(j)),succLe(i,j,'hyp'))
lemma('scope_sort_le_unshift',[i,j],[le(s(i),s(j))],le(i,j),unsucc(i,j,'hyp'))
lemma('scope_sort_strict',[i,j],[le(i,j),neg(eq(i,j))],lt(i,j),strict(i,j,'hyp','hyp'))
lemma('scope_sort_trans',[i,j,n],[lt(i,j),lt(j,n)],lt(i,n),ltLe(i,j,n,'hyp',weaken(j,n,'hyp')))
lemma('scope_sort_reversed_bound',[n,i,j],[eq(s(add(i,j)),n)],lt(j,n),witness(i,via(s(add(i,j)),'ring','hyp')))
const e=trans(s(add(j,y)),n,s(add(i,x)),fromEq(s(add(j,y)),n,'hyp'),fromEq(n,s(add(i,x)),sym('hyp')))
const lr=trans(add(s(i),y),add(j,y),add(i,x),plus(s(i),j,y,y,'hyp',refl(y)),unsucc(add(j,y),add(i,x),e))
lemma('scope_sort_reverse_order',[n,i,j,x,y],[eq(s(add(i,x)),n),eq(s(add(j,y)),n),lt(i,j)],lt(y,x),
 cancel(s(y),x,i,convert(add(s(y),i),add(x,i),add(s(i),y),add(i,x),lr)))
const ids=['scope_sort_len_unique','scope_sort_outside','scope_sort_shift','scope_sort_unshift','scope_sort_zero','scope_sort_le_shift','scope_sort_le_unshift','scope_sort_strict','scope_sort_trans','scope_sort_reversed_bound','scope_sort_reverse_order']
const f=id=>{const q=entries.get(id);return every(q.xs,impl(...q.hs,q.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_list_sort_indexes';lemma(id,[],[],conj(...ids.map(f)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
