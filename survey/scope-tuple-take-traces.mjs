import '../tools/proofs.mjs'
import {entries,vars,eq,lt,le,mul,neg,impl,every,and,conj,pack,lemma,request,use,intro,rw,sym} from '../tools/calculus.mjs'
import {ltLe,strict,zero,conflict,trans,fromEq,times,refl} from '../tools/order.mjs'
import {division as D} from '../tools/graphs.mjs'
import {sameR} from '../tools/division.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const [i,m,n,k,q,r,p,z]=vars('index firstLen secondLen base quotient rem quotient2 rem2')
lemma('scope_tuple_cast_bound',[i,m,n],[lt(i,m),le(m,n)],lt(i,n),ltLe(i,m,n))
lemma('scope_tuple_mul_le',[m,n,k],[le(m,n)],le(mul(m,k),mul(n,k)),times(m,n,k,k,'hyp',refl(k)))
lemma('scope_tuple_mul_bound',[i,m,n,k],[lt(i,mul(m,k)),le(m,n)],lt(i,mul(n,k)),ltLe(i,mul(m,k),mul(n,k),'hyp',times(m,n,k,k,'hyp',refl(k))))
lemma('scope_tuple_mul_pos',[i,m,k],[lt(i,mul(m,k))],lt(0,k),strict(0,k,zero(k),intro(conflict(i,mul(m,k),'hyp',trans(mul(m,k),0,i,fromEq(mul(m,k),0,rw(k,0,sym(),'ring')),zero(i))))))
lemma('scope_tuple_mod_unique',[i,k,q,r,p,z],[D(i,k,q,r),D(i,k,p,z)],eq(r,z),sameR(i,k,q,r,p,z,'hyp','hyp'))
const ids=['scope_tuple_cast_bound','scope_tuple_mul_le','scope_tuple_mul_bound','scope_tuple_mul_pos','scope_tuple_mod_unique']
const F=id=>{const d=entries.get(id);return every(d.xs,impl(...d.hs,d.goal))}
const bundle='scope_tuple_take_repeat';lemma(bundle,[],[],conj(...ids.map(F)),pack(...ids.map(x=>use(x))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='tuple_take_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
