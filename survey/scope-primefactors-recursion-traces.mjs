import '../tools/proofs.mjs'
import {entries,vars,s,mul,eq,lt,le,neg,impl,conj,every,intro,mp,both,lemma,apply,use,request,witness} from '../tools/calculus.mjs'
import {refl,zero,weaken,ltLe,conflict,convert,timesLt,notLe} from '../tools/order.mjs'
import {quotient as Q} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve,join} from 'node:path'
import {mkdirSync} from 'node:fs'
import assert from 'node:assert/strict'
const [n,m,q]=vars('n m quotient')
lemma('factor_rec_base_zero',[],[lt(1,0)],'bot',conflict(1,0,'hyp',zero(1)))
lemma('factor_rec_base_one',[],[lt(1,1)],'bot',mp(lt(1,1),use('lt_irrefl',1),'hyp'))
const lower=apply('quotient_lower',[n,m,q])
const pos=ltLe(0,1,n,refl(1),weaken(1,n,'hyp'))
const greater=convert(s(n),mul(m,q),s(mul(1,n)),mul(m,q),timesLt(1,m,n,q,'hyp',pos,'hyp'))
lemma('factor_rec_quotient_lt',[n,m,q],[lt(1,n),lt(1,m),Q(n,m,q)],lt(q,n),notLe(n,q,intro(conflict(n,mul(m,q),greater,lower))))
const ids=['factor_rec_base_zero','factor_rec_base_one','factor_rec_quotient_lt']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
lemma('scope_primefactors_recursion',[],[],conj(...ids.map(F)),both(use(ids[0]),both(use(ids[1]),use(ids[2]))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const id='scope_primefactors_recursion',proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}

