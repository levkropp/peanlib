import '../tools/proofs.mjs'
import {vars,s,add,eq,neg,imp,and,all,gen,gens,intro,mp,both,via,lemma,use,request} from '../tools/calculus.mjs'
import {ne,posSucc} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {resolve,join} from 'node:path'
import assert from 'node:assert/strict'
const [x,y]=vars('index otherIndex')
const inj=all(x,all(y,imp(eq(s(x),s(y)),eq(x,y))))
const nz=all(x,neg(eq(0,s(x))))
lemma('scope_bitindices_mem',[],[],and(inj,nz),both(gens([x,y],intro(mp(eq(add(x,1),add(y,1)),use('add_right_cancel',x,y,1),via(s(x),'ring',s(y),'hyp','ring')))),gen(x,ne(0,s(x),posSucc(x)))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const id='scope_bitindices_mem',proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);assert.ok(result.ok,JSON.stringify(result.trial?.issues));const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}finally{await worker.close()}
