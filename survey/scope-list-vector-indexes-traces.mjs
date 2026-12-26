import '../tools/proofs.mjs'
import {entries,vars,s,add,eq,lt,le,neg,impl,conj,every,both,lemma,apply,use,request,sym,witness,via} from '../tools/calculus.mjs'
import {refl,zero,eqLE,succLe,unsucc,notLt,leLt,ltLe,plus,convert} from '../tools/order.mjs'
import {addCan} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [n,m,i,j]=vars('vectorLength vectorLength2 vectorIndex vectorComplement')
lemma('scope_vector_length_unique',[n,m],[le(n,m),le(m,n)],eq(n,m),eqLE(n,m,'hyp','hyp'))
lemma('scope_vector_outside',[n,i],[neg(lt(i,n))],le(n,i),notLt(i,n,'hyp'))
lemma('scope_vector_shift',[n,i],[lt(i,n)],lt(s(i),s(n)),succLe(s(i),n,'hyp'))
lemma('scope_vector_unshift',[n,i],[lt(s(i),s(n))],lt(i,n),unsucc(s(i),n,'hyp'))
lemma('scope_vector_single_index',[i],[lt(i,1)],eq(i,0),eqLE(i,0,unsucc(i,0,'hyp'),zero(i)))
lemma('scope_vector_zero_index',[n],[],lt(0,s(n)),succLe(0,n,zero(n)))
lemma('scope_vector_nonempty_index',[n,i],[lt(i,n)],lt(0,n),leLt(0,i,n,zero(i),'hyp'))
lemma('scope_vector_bound_complement',[n,i,j],[eq(s(add(i,j)),n)],lt(j,n),witness(i,via(s(add(i,j)),'ring','hyp')))
lemma('scope_vector_append_left',[n,m,i],[lt(i,n)],lt(i,add(n,m)),ltLe(i,n,add(n,m),'hyp',witness(m,'rfl')))
lemma('scope_vector_append_right',[n,m,i],[lt(i,m)],lt(add(n,i),add(n,m)),convert(s(add(n,i)),add(n,m),add(n,s(i)),add(n,m),plus(n,n,s(i),m,refl(n),'hyp')))
const ids=['scope_vector_length_unique','scope_vector_outside','scope_vector_shift','scope_vector_unshift','scope_vector_single_index','scope_vector_zero_index','scope_vector_nonempty_index','scope_vector_bound_complement','scope_vector_append_left','scope_vector_append_right']
const f=id=>{const q=entries.get(id);return every(q.xs,impl(...q.hs,q.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_list_vector_indexes';lemma(id,[],[],conj(...ids.map(f)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
