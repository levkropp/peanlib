import '../tools/proofs.mjs'
import {vars,add,mul,eq,lt,le,neg,conj,every,imp,lemma,apply,use,pack,cases,rw,request} from '../tools/calculus.mjs'
import {refl,fromEq,convert,times,notLe} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {entries} from '../tools/calculus.mjs'
import {resolve} from 'node:path'
import assert from 'node:assert/strict'
const [a,b,c,d,n]=vars('a b c d n')
lemma('signed_value_one',[],[],eq(1,1),'rfl')
lemma('signed_neg_magnitude',[a,b],[],eq(add(a,b),add(b,a)),'ring')
lemma('signed_mul_magnitude',[a,b,c,d],[],eq(add(add(mul(a,c),mul(b,d)),add(mul(b,c),mul(a,d))),mul(add(a,b),add(c,d))),'ring')
lemma('signed_square_magnitude_bound',[n],[],le(n,mul(n,n)),cases(le(n,mul(n,n)),le(n,0),
 rw(n,0,apply('rp_zero_equal',[n]),convert(0,mul(0,0),0,0,refl(0))),
 convert(n,mul(n,n),mul(1,n),mul(n,n),times(1,n,n,n,notLe(n,0,'hyp'),refl(n)))))
const claims=['signed_value_one','signed_neg_magnitude','signed_mul_magnitude','signed_square_magnitude_bound']
const forms=claims.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((q,p)=>imp(p,q),e.goal))})
lemma('scope_signed_magnitude_zero_ring',[],[],conj(...forms),pack(...claims.map(k=>use(k))))
const proof=request('scope_signed_magnitude_zero_ring'),task=['pa',proof[1],'?']
const worker=prover([])
try{
 const t=Date.now();const r=await worker.verify(task,proof,{receiptMode:'checked'})
 if(!r.ok){console.log(JSON.stringify(r.trial.issues));process.exitCode=1}
 else {saveResult(r,resolve(process.argv[2]));console.log('verified',Date.now()-t,'ms',r.evidence.receiptSchema,r.evidence.peanis)}
}finally{await worker.close()}
