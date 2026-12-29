import '../../../tools/proofs.mjs'
import {vars,lemma,request,eq,add,mul,imp,every,gens,both,intro,congr,via,sym,apply,witnesses} from '../../../tools/calculus.mjs'
import {quotient as Q,remainder as R,modEq as M} from '../../../tools/graphs.mjs'
import {residuesEqual} from '../../../tools/mod-order.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../../tools/prover.mjs'
const [m,a,b,x,y,q,p,u,w,t]=vars('m a b x y q p u w t')
const lhs=add(a,mul(m,p)), rhs=add(b,mul(m,q))
const aq=add(mul(m,q),x),bp=add(mul(m,p),y)
const hA=apply('quot_rem_identity',[a,m,q,x]),hB=apply('quot_rem_identity',[b,m,p,y])
const rev=via(add(aq,mul(m,p)),congr(t,add(t,mul(m,p)),a,aq,sym(hA)),
  add(add(mul(m,p),x),mul(m,q)),'ring',
  add(bp,mul(m,q)),congr(t,add(add(mul(m,p),t),mul(m,q)),x,y,'hyp'),
  congr(t,add(t,mul(m,q)),bp,b,hB))
const eqBal=eq(add(a,mul(m,u)),add(b,mul(m,w)))
const fwd=residuesEqual(m,a,b,x,y,witnesses([u,w],'hyp'),'hyp','hyp')
const name='cloud_nat_balanced_remainder_cast'
lemma(name,[m,a,b,x,y,q,p],[R(a,m,x),R(b,m,y),Q(a,m,q),Q(b,m,p)],
  ['and',imp(eq(x,y),eq(lhs,rhs)),every([u,w],imp(eqBal,eq(x,y)))],both(intro(rev),gens([u,w],intro(fwd))))
const worker=prover([])
try{
 const proof=request(name),task=['pa',proof[1],'?']; console.log(name,JSON.stringify(proof).length)
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]); console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,8).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));if(!r.results[0]?.ok)process.exitCode=1}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,5));process.exitCode=1}else{const out='.work/next58-modeq/receipt';saveResult(r,out);console.log('retained',installReplayArtifacts(r,out));console.log('stock',r.evidence.sha256)}}
}finally{await worker.close()}
