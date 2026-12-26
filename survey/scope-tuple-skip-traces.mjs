import '../tools/proofs.mjs'
import {entries,vars,s,add,eq,lt,le,neg,imp,impl,every,and,conj,both,pack,left,right,apply,lemma,request,use,mp,via,sym,cases} from '../tools/calculus.mjs'
import {ltLe,succLe,refl,zero,notLt,change} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const [n,p,i,x,y]=vars('length pivot index out otherOut')
const G=(p,i,x)=>and(imp(lt(i,p),eq(x,i)),imp(le(p,i),eq(x,s(i))))
const low=(p,i,x,d='hyp',h='hyp')=>mp(lt(i,p),left(imp(le(p,i),eq(x,s(i))),d),h)
const high=(p,i,x,d='hyp',h='hyp')=>mp(le(p,i),right(imp(lt(i,p),eq(x,i)),d),h)
lemma('scope_skip_low_bound',[n,i],[lt(i,n)],lt(i,s(n)),ltLe(i,n,s(n),'hyp',use('le_succ',n)))
lemma('scope_skip_high_bound',[n,i],[lt(i,n)],lt(s(i),s(n)),succLe(s(i),n))
lemma('scope_skip_unique',[p,i,x,y],[G(p,i,x),G(p,i,y)],eq(x,y),cases(eq(x,y),lt(i,p),via(i,low(p,i,x),sym(low(p,i,y))),via(s(i),high(p,i,x,'hyp',notLt(i,p)),sym(high(p,i,y,'hyp',notLt(i,p))))))
lemma('scope_skip_zero',[i,x],[G(0,i,x)],eq(x,s(i)),high(0,i,x,'hyp',zero(i)))
lemma('scope_skip_bound',[n,p,i,x],[lt(i,n),G(p,i,x)],lt(x,s(n)),cases(lt(x,s(n)),lt(i,p),change(t=>lt(t,s(n)),i,x,sym(low(p,i,x)),apply('scope_skip_low_bound',[n,i],['hyp'])),change(t=>lt(t,s(n)),s(i),x,sym(high(p,i,x,'hyp',notLt(i,p))),apply('scope_skip_high_bound',[n,i],['hyp']))))
const ids=['matrix_selector','scope_skip_low_bound','scope_skip_high_bound','scope_skip_unique','scope_skip_zero','scope_skip_bound']
const F=id=>{const d=entries.get(id);return every(d.xs,impl(...d.hs,d.goal))}
const bundle='scope_tuple_skip';lemma(bundle,[],[],conj(...ids.map(F)),pack(...ids.map(x=>use(x))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='tuple_skip_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
