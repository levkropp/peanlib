import '../../../tools/proofs.mjs'
import {vars,lemma,apply,use,request,neg,eq,le,lt,add,mul,s,have,sym,imp,impl,conj,pack,every,gens,intros,exists,obtain,invoke,congr} from '../../../tools/calculus.mjs'
import {power as P} from '../../../tools/graphs.mjs'
import {appendParts} from '../../../tools/append.mjs'
import {refl,zero,times,timesLt,convert,leLt,ltLe,trans,weaken,posPred,change} from '../../../tools/order.mjs'
import {pos} from '../../../tools/divisibility.mjs'
import {peelPower,setPower} from '../../../tools/power.mjs'
import {powPos} from '../../../tools/fact.mjs'
import {readPower} from '../../../tools/recursion.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../../tools/prover.mjs'
const [a,b,n,m,k,x,y,u,w,t,i,j,code,stride,idx,last,newcode,newstride]=vars('a b n m k x y u w t i j code stride idx last newcode newstride')
const mono=(a,b,n,x,y,d='hyp')=>invoke([k,i,j],[P(a,k,i),P(b,k,j)],le(i,j),[n,x,y],['hyp','hyp'],apply('power_mono_base',[a,b],[d]))
const bp=leLt(0,a,b,zero(a),'hyp')
const lessMul=leLt(mul(u,a),mul(w,a),mul(w,b),times(u,w,a,a,mono(a,b,n,u,w,weaken(a,b)),refl(a)),convert(s(mul(w,a)),mul(w,b),s(mul(a,w)),mul(b,w),timesLt(a,b,w,w,'hyp',powPos(b,n,w,bp),refl(w))))
lemma('cloud_pow_monotone_strict_succ',[a,b,n,x,y],[lt(a,b),P(a,s(n),x),P(b,s(n),y)],lt(x,y),
 peelPower(a,n,x,u,peelPower(b,n,y,w,convert(s(x),y,s(mul(u,a)),mul(w,b),lessMul,congr(t,s(t),x,mul(u,a)),sym()))))
// Reuse the precise checked congruence construction of the earlier torsion-free proof.
const strictBase=(a,b,n,x,y)=>obtain(k,eq(n,s(k)),posPred(n,pos(n)),apply('cloud_pow_monotone_strict_succ',[a,b,k,x,y],['hyp',setPower(a,n,s(k),x,'hyp'),setPower(b,n,s(k),y,'hyp')]))
const expMono=(a,m,n,x,y,hp='hyp',h='hyp')=>apply('power_mono_exponent',[a,m,n,x,y],[hp,h,'hyp','hyp'])
const baseH=[neg(eq(a,0)),neg(eq(b,0)),le(a,b),le(m,n),P(a,m,x),P(b,n,y)]
lemma('cloud_pow_pair_mono',[a,b,m,n,x,y],baseH,le(x,y),
  readPower(b,m,u,trans(x,u,y,mono(a,b,m,x,u),expMono(b,m,n,u,y,pos(b)))))
const selfH=[neg(eq(a,0)),neg(eq(b,0)),lt(a,b),P(a,a,x),P(b,b,y)]
lemma('cloud_pow_self_strict',[a,b,x,y],selfH,lt(x,y),
  readPower(b,a,u,ltLe(x,u,y,strictBase(a,b,a,x,u),expMono(b,a,b,u,y,pos(b),weaken(a,b)))))
const ap=every([code,stride,idx,last],exists([newcode,newstride],conj(...appendParts(code,stride,idx,last,newcode,newstride))))
const monoLaw=every([a,b,m,n,x,y],impl(...baseH,le(x,y)))
const strictLaw=every([a,b,x,y],impl(...selfH,lt(x,y)))
const id='cloud_nat_pow_monotone_bundle'
lemma(id,[],[],conj(ap,monoLaw,strictLaw),pack(
  gens([code,stride,idx,last],use('beta_append',code,stride,idx,last)),
  gens([a,b,m,n,x,y],intros(baseH.length,apply('cloud_pow_pair_mono',[a,b,m,n,x,y]))),
  gens([a,b,x,y],intros(selfH.length,apply('cloud_pow_self_strict',[a,b,x,y])))))
const worker=prover([])
try{
 const proof=request(id),task=['pa',proof[1],'?']
 console.log(id,JSON.stringify(proof).length)
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,8).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));if(!r.results[0]?.ok)process.exitCode=1}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,5));process.exitCode=1}else{const out='.work/next57-pow/receipt';saveResult(r,out);console.log('retained',installReplayArtifacts(r,out));console.log('stock',r.evidence.sha256)}}
}finally{await worker.close()}
