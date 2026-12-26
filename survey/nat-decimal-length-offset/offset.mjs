import '../../tools/proofs.mjs'
import {vars,add,eq,lemma,request,congr,via} from '../../tools/calculus.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [a,b,k,x]=vars('long short offset variable')
lemma('scope_digit_accumulator_length_offset',[a,b,k],[eq(a,add(b,k))],
  eq(add(a,1),add(add(b,1),k)),
  via(add(add(b,k),1),congr(x,add(x,1),a,add(b,k),'hyp'),'ring'))
const w=prover([])
try {
 const req=request('scope_digit_accumulator_length_offset'),task=[req[0],req[1],'?']
 const r=await w.verify(task,req)
 console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,3).map(e=>({reason:e.reason,path:e.path,goal:e.goal}))))
 if(r.ok&&r.kernel)saveResult(r,here('.work/decimal-length-offset/certificate'))
} finally{await w.close()}
