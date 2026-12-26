import '../tools/proofs.mjs'
import {entries,vars,s,add,mul,eq,lt,le,neg,impl,conj,every,both,lemma,use,request} from '../tools/calculus.mjs'
import {refl,plus,plusLt,times,timesLt,convert} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,d,i,j]=vars('rangeStart rangeStep rangeIndex rangeIndex2')
const l=add(a,mul(d,i)),r=add(a,mul(d,j))
lemma('scope_range_order_weak',[a,d,i,j],[le(i,j)],le(l,r),
 convert(l,r,add(mul(i,d),a),add(mul(j,d),a),plus(mul(i,d),mul(j,d),a,a,times(i,j,d,d,'hyp',refl(d)),refl(a))))
lemma('scope_range_order_strict',[a,d,i,j],[lt(0,d),lt(i,j)],lt(l,r),
 convert(s(l),r,s(add(mul(i,d),a)),add(mul(j,d),a),plusLt(mul(i,d),mul(j,d),a,a,timesLt(i,j,d,d,'hyp','hyp',refl(d)),refl(a))))
const ids=['scope_range_order_weak','scope_range_order_strict']
const f=id=>{const q=entries.get(id);return every(q.xs,impl(...q.hs,q.goal))}
const id='scope_list_sort_numeric';lemma(id,[],[],conj(...ids.map(f)),both(use(ids[0]),use(ids[1])))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
