import '../tools/proofs.mjs'
import {vars,add,mul,eq,lt,and,both,lemma,apply,request} from '../tools/calculus.mjs'
import {posSucc,refl} from '../tools/order.mjs'
import {quotient as Q,remainder as R} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [n,q,r]=vars('number quotient remainder')
for(const [key,bit] of [['even',0],['odd',1]]){
  const v=bit===0?mul(2,n):add(mul(2,n),1)
  const d=both(bit===0?posSucc(1):refl(2),'ring')
  const qproof=apply('division_quotient',[v,2,n,bit],[d])
  const rproof=apply('division_remainder',[v,2,n,bit],[d])
  lemma('scope_bitindices_'+key,[n,q,r],[Q(v,2,q),R(v,2,r)],and(eq(q,n),eq(r,bit)),both(apply('quotient_unique',[v,2,q,n],['hyp',qproof]),apply('remainder_unique',[v,2,r,bit],['hyp',rproof])))
}
const ids=['scope_bitindices_even','scope_bitindices_odd']
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([]);let failures=0
try{for(const id of ids.filter(k=>process.argv.length<4||process.argv.slice(3).includes(k))){const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){failures++;console.log(id,JSON.stringify(result.trial.issues.map(({reason,path})=>({reason,path}))));continue}const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
assert.equal(failures,0)
