import '../tools/proofs.mjs'
import {entries,vars,v,s,add,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,pack,via,sym,rw,lemma,apply,use,have,invoke,request} from '../tools/calculus.mjs'
import {refl,ltLe,change,notLt,cancelLt,plusLt,plus,zero,convert} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const [p,q,r,i,j,t]=vars('prefix suffix payload index relative witness')
const Gap=(p,q,i)=>ex(j,and(lt(j,q),eq(i,add(p,j))))
const Append=(p,q,i)=>either(lt(i,p),Gap(p,q,i))
const splitEq=eq(add(p,t),i)
const shifted=change(x=>lt(x,add(p,q)),i,add(p,t),sym(),'hyp')
const comm=change(x=>lt(x,add(p,q)),add(p,t),add(t,p),'ring',shifted)
const bound=cancelLt(t,q,p,change(x=>lt(add(t,p),x),add(p,q),add(q,p),'ring',comm))
lemma('scope_rewrite_append_split',[p,q,i],[lt(i,add(p,q))],Append(p,q,i),intro(obtain(t,splitEq,notLt(i,p,'hyp'),witness(t,both(bound,sym())))))
const [n,d]=vars('total offset')
const complement=ex(j,eq(add(add(i,j),1),n))
lemma('scope_rewrite_reverse_index',[n,i],[lt(i,n)],complement,
  obtain(d,eq(add(s(i),d),n),'hyp',witness(d,change(x=>eq(x,n),add(s(i),d),add(add(i,d),1),'ring','hyp'))))
const ids=['scope_rewrite_append_split','scope_rewrite_reverse_index']
const full=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_cfg_reverse';lemma(bundle,[],[],conj(...ids.map(full)),pack(...ids.map(id=>use(id))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='cfg_reverse_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}