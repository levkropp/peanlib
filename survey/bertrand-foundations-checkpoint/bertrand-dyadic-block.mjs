import '../../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,ex,conj,every,impl,all,intro,gen,gens,intros,invoke,mp,witness,witnesses,pack,lemma,request,use,apply,sym,have} from '../../tools/calculus.mjs'
import {power as P,quotient as Q,sqrt as S} from '../../tools/graphs.mjs'
import {refl,trans,times,conflict,change,ltLe,leLt,posMul,notLt,notLe,convert} from '../../tools/order.mjs'
import {readQ} from '../../tools/mod-order.mjs'
import {lowerQ,upperQ} from '../../tools/division.mjs'
import {readLog,revealLog} from '../../tools/logarithm.mjs'
import {samePower,readPower} from '../../tools/recursion.mjs'
import {powPos} from '../../tools/fact.mjs'
import {fromRoot} from '../../tools/sqrt.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {bin,closedEq} from './bertrand-binary-arith.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [n,h,t,u,b,i,x,y,r,z,a,c]=vars('input quotient logarithm dyadic power index powerA powerB root replace coefficient factor')
const A=mul(128,64),C=mul(16,16),U=mul(u,u)
const fourA=mul(4,A),square=x=>mul(x,x)
const Apos=witness(bin(8191),closedEq(add(1,bin(8191)),A))
const hPos=pos(h,intro(conflict(n,A,
 convert(s(n),A,s(n),mul(A,s(h)),upperQ(n,A,h,Apos),'rfl',
   change(z=>eq(mul(A,s(h)),z),mul(A,s(0)),A,use('mul_one',A),
     change(z=>eq(mul(A,s(h)),mul(A,s(z))),h,0,'hyp','rfl'))),'hyp')))
const pow2pair=invoke([i,x,y],[P(2,i,x),P(2,i,y)],P(mul(2,2),i,mul(x,y)),[t,u,u],['hyp','hyp'],use('power_mul_bases',2,2))
const bEq=samePower(4,t,b,U,'hyp',change(z=>P(z,t,U),mul(2,2),4,'ring',pow2pair))
const lo=change(z=>le(mul(A,z),n),b,U,bEq,trans(mul(A,b),mul(A,h),n,times(A,A,b,h,refl(A),'hyp'),lowerQ(n,A,h)))
lemma('bertrand_block_mul_reorder',[a,c],[],eq(mul(a,mul(c,4)),mul(mul(4,a),c)),'ring')
const hi=change(z=>lt(n,mul(fourA,z)),b,U,bEq,
 ltLe(n,mul(A,s(h)),mul(fourA,b),upperQ(n,A,h,Apos),
 convert(mul(A,s(h)),mul(fourA,b),mul(A,s(h)),mul(A,mul(b,4)),times(A,A,s(h),mul(b,4),refl(A),'hyp'),'rfl',use('bertrand_block_mul_reorder',A,b))))
const block=ex(t,ex(u,conj(P(2,t,u),lt(0,u),le(mul(A,U),n),lt(n,mul(fourA,U)))))
lemma('scope_bertrand_dyadic_block',[n],[le(A,n)],block,
 readQ(n,A,h,readLog(4,h,t,revealLog(4,h,t,b,
 readPower(2,t,u,witnesses([t,u],pack('hyp',powPos(2,t,u,witness(1)),lo,hi))),witness(2),hPos))))
// Root bound from n < 4*A*u² and sqrt²≤2n: 256²=8*8192.
const cutoff=mul(C,u), upperN=mul(fourA,U)
lemma('bertrand_block_square_mul',[a,c],[],eq(mul(mul(a,c),mul(a,c)),mul(mul(a,a),mul(c,c))),'ring')
const cutoffEq=closedEq(mul(C,C),mul(2,fourA))
const upper2=change(z=>lt(mul(2,n),z),mul(2,upperN),square(cutoff),
 sym(use('bertrand_block_square_mul',C,u)),
 // rewrite exact closed coefficient before changing final square shape
 change(z=>lt(mul(2,n),mul(z,U)),mul(2,fourA),mul(C,C),sym(cutoffEq),
   change(z=>lt(mul(2,n),z),mul(2,upperN),mul(mul(2,fourA),U),sym(use('mul_assoc',2,fourA,U)),
    apply('rp_mul_lt_mul',[n,upperN,2,2],['hyp',witness(1),refl(2)]))))
// the previous multiplication orders differ; use explicit commutation of 2 and n.
const upperSquare=change(z=>lt(mul(2,n),z),mul(mul(C,C),U),square(cutoff),sym(use('bertrand_block_square_mul',C,u)),
 change(z=>lt(mul(2,n),mul(z,U)),mul(2,fourA),mul(C,C),sym(cutoffEq),
 change(z=>lt(mul(2,n),z),mul(2,upperN),mul(mul(2,fourA),U),sym(use('mul_assoc',2,fourA,U)),
 convert(s(mul(2,n)),mul(2,upperN),s(mul(n,2)),mul(upperN,2),
   apply('rp_mul_lt_mul',[n,upperN,2,2],['hyp',witness(1),refl(2)]),
   ['congrS',use('mul_comm',2,n)],use('mul_comm',upperN,2)))))
lemma('scope_bertrand_dyadic_root_bound',[n,u,r],[lt(n,mul(fourA,U)),S(mul(2,n),r)],lt(r,cutoff),
 notLe(cutoff,r,intro(conflict(mul(2,n),square(cutoff),upperSquare,fromRoot(cutoff,mul(2,n),r,'hyp')))))
if(process.argv[1]&&process.argv[1].endsWith('bertrand-dyadic-block.mjs')){
const worker=prover([])
try{for(const id of process.argv.slice(2)){const req=request(id),task=[req[0],req[1],'?'];const start=Date.now(),r=await worker.verify(task,req);console.log(id,r.ok,r.kernel,Date.now()-start,JSON.stringify(r.trial?.issues?.slice(0,1).map(e=>({path:e.path,reason:e.reason}))));if(r.ok&&r.kernel)saveResult(r,here('.work/int-prime-reuse/'+id+'-proof'))}}finally{await worker.close()}

}
