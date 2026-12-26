import '../../tools/proofs.mjs'
import {v,vars,mul,eq,imp,all,gen,intro,intros,mp,have,witness,via,congr,lemma,request,invoke} from '../../tools/calculus.mjs'
import {divides as dvd} from '../../tools/sequence.mjs'
import {gcd as G,coprime as C} from '../../tools/graphs.mjs'
import {factor} from '../../tools/divisibility.mjs'
import {intoG,dividesThrough} from '../../tools/euclid.mjs'
import {json,here} from '../../tools/environment.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
const sq=x=>mul(x,x)
const sf=m=>{const d=v('square divisor');return all(d,imp(dvd(sq(d),m),eq(d,1)))}
const [m,n,g,q,d,u,w,t,z]=vars('m n gcd quotient divisor left right tmp val')
const dM=dividesThrough(d,q,m,'hyp',witness(g,via(mul(g,q),'ring','hyp')))
const dG=intoG(m,n,g,d)
const dSqM=factor(d,g,u,factor(d,q,w,witness(mul(u,w),via(mul(mul(d,u),mul(d,w)),'ring',mul(g,mul(d,w)),congr(t,mul(t,mul(d,w)),mul(d,u),g),mul(g,q),congr(t,mul(g,t),mul(d,w),q),'hyp'))))
lemma('scope_squarefree_coprime_div_gcd',[m,n,g,q],[sf(m),G(m,n,g),eq(mul(g,q),m)],C(q,n),gen(d,intros(2,have(dvd(d,m),dM,have(dvd(d,g),dG,invoke([z],[dvd(sq(z),m)],eq(z,1),[d],[dSqM]))))))
const req=request('scope_squarefree_coprime_div_gcd'),worker=prover([]),out=here('.work/int-prime-reuse/squarefree-coprime-gcd-proof')
try{const r=await worker.verify([req[0],req[1],'?'],req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues));if(!r.ok||!r.kernel)process.exitCode=1;else saveResult(r,out)}finally{await worker.close()}
