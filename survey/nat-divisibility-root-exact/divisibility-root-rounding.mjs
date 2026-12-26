import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,all,gen,intro,both,lemma,request,apply} from '../../tools/calculus.mjs'
import {quotient as Q} from '../../tools/graphs.mjs'
import {iff} from '../../tools/divisibility.mjs'
import {trans,times,refl} from '../../tools/order.mjs'
import {json,here} from '../../tools/environment.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
const [e,n,f,t,c,k]=vars('exponent divisor floor offset ceil target')
const floor=iff(le(k,f),le(mul(n,k),e))
const ceil=iff(le(c,k),le(e,mul(n,k)))
const covers=apply('rounded_division_covers',[e,n,t,c])
const least=apply('rounded_division_least',[e,n,t,c,k])
const ceilProof=both(intro(trans(e,mul(n,c),mul(n,k),covers,times(n,n,c,k,refl(n)))),intro(least))
lemma('scope_divisibility_root_rounding',[e,n,f,t,c],[lt(0,n),Q(e,n,f),eq(s(t),add(e,n)),Q(t,n,c)],all(k,['and',floor,ceil]),gen(k,both(apply('le_quotient_iff',[e,n,f,k]),ceilProof)))
const req=request('scope_divisibility_root_rounding'),worker=prover([]),out=here('.work/int-prime-reuse/divisibility-root-rounding-proof')
try{const r=await worker.verify([req[0],req[1],'?'],req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues));if(!r.ok||!r.kernel)process.exitCode=1;else saveResult(r,out)}finally{await worker.close()}
