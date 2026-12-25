import '../tools/proofs.mjs'
import {vars,s,lt,and,every,all,imp,both,lemma,use,request} from '../tools/calculus.mjs'
import {posSucc} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
const [x,y]=vars('oldLower oldUpper')
const p=all(x,all(y,imp(lt(x,y),lt(s(x),s(y)))))
const q=all(x,lt(0,s(x)))
const {gens,intro,gen}=await import('../tools/calculus.mjs')
const {succLe}=await import('../tools/order.mjs')
lemma('scope_bitindices_order',[],[],and(p,q),both(gens([x,y],intro(succLe(s(x),y,'hyp'))),gen(x,posSucc(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const id='scope_bitindices_order',proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);assert.ok(result.ok,JSON.stringify(result.trial?.issues));const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}finally{await worker.close()}
