import '../../../tools/proofs.mjs'
import {entries,vars,eq,and,every,impl,lemma,use,both,request} from '../../../tools/calculus.mjs'
import {power as P} from '../../../tools/graphs.mjs'
import {samePower} from '../../../tools/recursion.mjs'
import {prover,saveResult} from '../../../tools/prover.mjs'
import {sha,line} from '../../../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {resolve,join} from 'node:path'
const [b,l,p,q]=vars('cardBase cardLen cardCount cardPower')
lemma('scope_finite_function_card_unique',[b,l,p,q],[P(b,l,p),P(b,l,q)],eq(p,q),samePower(b,l,p,q,'hyp','hyp'))
const F=id=>{const d=entries.get(id);return every(d.xs,impl(...d.hs,d.goal))}
const bundle='scope_finite_function_card';lemma(bundle,[],[],and(F('power_total'),F('scope_finite_function_card_unique')),both(use('power_total'),use('scope_finite_function_card_unique')))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='finite_function_card_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
