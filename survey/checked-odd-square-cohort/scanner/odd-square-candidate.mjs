import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,and,conj,all,every,ex,gen,intro,intros,mp,ap,both,pack,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,congr,request} from '../tools/calculus.mjs'
import {refl,fromEq,trans,plus,convert} from '../tools/order.mjs'
import {sub,remainder as R,division as D} from '../tools/graphs.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {subEq} from '../tools/truncated.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [n,q,r,t,x]=vars('n q r t x')
const odd=add(mul(2,n),1),square=mul(odd,odd),eqn=q=>eq(square,add(mul(8,q),1))
const pair=eq(mul(2,q),mul(n,add(n,1)))
const toEight=via(add(mul(4,mul(n,add(n,1))),1),'ring',
 add(mul(4,mul(2,q)),1),congr(x,add(mul(4,x),1),mul(n,add(n,1)),mul(2,q),sym('hyp')),'ring')
lemma('signed_odd_square_eight_affine',[n],[],ex(q,eqn(q)),
 obtain(q,pair,use('nat_two_dvd_mul_add_one',n),witness(q,toEight)))
const qEq=eqn(q)
const dEq=via(add(mul(8,q),1),'ring',sym('hyp'))
const D4=D(square,4,mul(2,q),1)
const oneRemProof=obtain(q,qEq,use('signed_odd_square_eight_affine',n),apply('division_remainder',[square,4,mul(2,q),1],[both(witness(2,'ring'),dEq)]))
lemma('signed_odd_square_mod_four',[n,r],[R(square,4,r)],eq(r,1),apply('remainder_unique',[square,4,r,1],['hyp',oneRemProof]))
const oneLe=witness(mul(8,q),via(add(mul(8,q),1),'ring',sym('hyp')))
const tEq=subEq(square,1,t,oneLe,'hyp')
const d=mp(eq(add(1,mul(8,q)),add(1,t)),use('add_left_cancel',mul(8,q),t,1),via(square,via(add(mul(8,q),1),'ring',sym('hyp')),sym(tEq)))
lemma('signed_odd_square_div_eight',[n,t],[sub(square,1,t)],dvd(8,t),
 obtain(q,qEq,use('signed_odd_square_eight_affine',n),witness(q,d)))
const names=['signed_odd_square_mod_four','signed_odd_square_div_eight']
const forms=names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((q,p)=>imp(p,q),e.goal))})
lemma('scope_signed_odd_square_bundle',[],[],and(...forms),both(...names.map(k=>use(k))))
const proof=request('scope_signed_odd_square_bundle'),task=['pa',proof[1],'?']
console.log('proof bytes',JSON.stringify(proof).length)
const worker=prover([])
try{
 const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked'})
 if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({path:i.path,reason:i.reason,claim:i.claim,goal:i.goal}))));process.exitCode=1}
 else {saveResult(r,resolve(process.argv[2]));console.log('checked odd square',Date.now()-t,'ms',r.evidence.receiptSchema,r.evidence.peanis)}
}finally{await worker.close()}
