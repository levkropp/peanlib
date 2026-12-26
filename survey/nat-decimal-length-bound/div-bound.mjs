import '../../tools/proofs.mjs'
import {vars,mul,add,eq,lt,lemma,request} from '../../tools/calculus.mjs'
import {plus,zero,refl,convert,leLt,change,cancelMulLt} from '../../tools/order.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [b,q,r,n,t]=vars('base quotient remainder numerator threshold')
const prod=mul(b,q),rhs=mul(b,t)
const lo=convert(mul(q,b),n,add(prod,0),add(prod,r),plus(prod,prod,0,r,refl(prod),zero(r)),'ring','hyp')
const hi=leLt(mul(q,b),n,rhs,lo,'hyp')
const comm=change(x=>lt(mul(q,b),x),rhs,mul(t,b),'ring',hi)
lemma('scope_div_bound_below_product',[b,q,r,n,t],[eq(add(prod,r),n),lt(n,rhs)],lt(q,t),cancelMulLt(q,t,b,comm))
const w=prover([])
try {
 const req=request('scope_div_bound_below_product'),task=[req[0],req[1],'?']
 const r=await w.verify(task,req)
 console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,3).map(e=>({reason:e.reason,path:e.path,goal:e.goal}))))
 if(r.ok&&r.kernel)saveResult(r,here('.work/decimal-length/certificate'))
} finally{await w.close()}
