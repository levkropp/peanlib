import '../../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,intro,mp,lemma,request,apply,use,via,sym,cases,congr} from '../../tools/calculus.mjs'
import {refl,zero,posSucc,strict,ne,convert,times,conflict} from '../../tools/order.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
import fs from 'node:fs'
const [n,t]=vars('sqrtWitness sqrtReplace')
const zeroCase=intro(mp(eq(0,2),ne(0,2,posSucc(1)),via(mul(0,0),'ring',mul(n,n),sym(congr(t,mul(t,t),n,0,'hyp')),'hyp')))
const oneCase=intro(mp(eq(1,2),ne(1,2,refl(2)),via(mul(1,1),'ring',mul(n,n),sym(congr(t,mul(t,t),n,1,'hyp')),'hyp')))
const atLeast2=strict(1,n,pos(n),intro(mp(eq(n,1),'hyp',sym())))
const largeCase=intro(conflict(2,4,use('le_succ',3),convert(4,2,mul(2,2),mul(n,n),times(2,n,2,n,atLeast2,atLeast2),'ring','hyp')))
lemma('scope_irrational_sqrt_two',[n],[],neg(eq(mul(n,n),2)),cases(neg(eq(mul(n,n),2)),eq(n,0),zeroCase,cases(neg(eq(mul(n,n),2)),eq(n,1),oneCase,largeCase)))
const w=prover([]),dir=here('.work/sqrt-two-semantic30/receipt');if(fs.existsSync(dir))throw Error('receipt already exists')
try{const proof=request('scope_irrational_sqrt_two'),task=[...proof.slice(0,2),'?'];const res=await w.verify(task,proof,{retainArtifacts:true});if(!res.ok)throw Error(JSON.stringify(res.trial?.issues?.map(i=>({reason:i.reason,path:i.path,claim:i.claim,expected:i.expected,actual:i.actual}))));saveResult(res,dir);installReplayArtifacts(res,dir);console.log('PA VERIFIED exact nonsquare of 2')}finally{await w.close()}


