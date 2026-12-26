import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,imp,neg,intro,gen,all,every,impl,invoke,mp,witness,lemma,request,use,apply,sym} from '../../tools/calculus.mjs'
import {power as P} from '../../tools/graphs.mjs'
import {refl,ne,trans,times,plus,convert,plusLt,timesLt,cancelMulLt,posMul} from '../../tools/order.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [t,u,n,r,q,i,x]=vars('dyadicIndex twoPower input root quotient index witness')
import {bin,closedEq} from './bertrand-binary-arith.mjs'
const A=mul(128,64),C=mul(16,16),U=mul(u,u)
const [a,b,c0,z]=vars('coefficient coefficient2 coefficient3 factor')
lemma('bertrand_exponent_monomial',[a,b,c0,z],[],eq(mul(a,mul(mul(b,z),mul(c0,z))),mul(mul(a,mul(b,c0)),mul(z,z))),'ring')
lemma('bertrand_exponent_sum3',[a,b],[],eq(mul(add(mul(2,a),b),3),add(mul(3,b),mul(2,mul(3,a)))),'ring')
lemma('bertrand_exponent_double3',[a],[],eq(add(mul(2,a),mul(2,mul(2,a))),mul(mul(2,a),3)),'ring')
const L=add(16,mul(2,t)),E=mul(L,s(r))
const twoNotOne=intro(mp(eq(1,2),ne(1,2,witness(0)),sym()))
const linear=invoke([i,x],[P(2,i,x)],le(mul(2,i),x),[t,u],['hyp'],apply('nat_mul_le_pow',[2],[twoNotOne]))
const lBound=convert(L,mul(17,u),L,add(mul(16,u),u),plus(16,mul(16,u),mul(2,t),u,convert(16,mul(16,u),mul(16,1),mul(16,u),times(16,16,1,u,refl(16),'hyp'),sym(use('mul_one',16)),'rfl'),linear),'rfl',sym(use('succ_mul',16,u)))
const bound=times(L,mul(17,u),s(r),mul(C,u),lBound,'hyp')
const upto=times(3,3,E,mul(mul(17,u),mul(C,u)),refl(3),bound)
const c=mul(3,mul(17,C)),d=mul(2,A)
const numericLt=witness(bin(3327),closedEq(add(s(c),bin(3327)),d))
const strict=timesLt(c,d,U,U,numericLt,posMul(u,u,'hyp','hyp'),refl(U))
const lower=times(2,2,mul(A,U),n,refl(2),'hyp')
// Use correct strict transitivity through the two bounds, avoiding any real exponent.
import {ltLe,leLt} from '../../tools/order.mjs'
const eLt=ltLe(mul(3,E),mul(d,U),mul(2,n),
 leLt(mul(3,E),mul(c,U),mul(d,U),convert(mul(3,E),mul(c,U),mul(3,E),mul(3,mul(mul(17,u),mul(C,u))),upto,'rfl',use('bertrand_exponent_monomial',3,17,C,u)),strict),
 convert(mul(d,U),mul(2,n),mul(2,mul(A,U)),mul(2,n),lower,use('mul_assoc',2,A,U),'rfl'))
const qBound=times(2,2,mul(3,q),mul(2,n),refl(2),'hyp')
const combined=plusLt(mul(3,E),mul(2,n),mul(2,mul(3,q)),mul(2,mul(2,n)),eLt,qBound)
lemma('scope_bertrand_discrete_exponent',[t,u,n,r,q],[P(2,t,u),lt(0,u),le(mul(A,U),n),le(s(r),mul(C,u)),le(mul(3,q),mul(2,n))],lt(add(mul(2,q),E),mul(2,n)),
 cancelMulLt(add(mul(2,q),E),mul(2,n),3,
 convert(s(mul(add(mul(2,q),E),3)),mul(mul(2,n),3),s(add(mul(3,E),mul(2,mul(3,q)))),add(mul(2,n),mul(2,mul(2,n))),combined,['congrS',use('bertrand_exponent_sum3',q,E)],use('bertrand_exponent_double3',n))))
if(process.argv[1]&&process.argv[1].endsWith('bertrand-discrete-exponent-binary.mjs')){
const w=prover([])
try{const req=request('scope_bertrand_discrete_exponent'),t=[req[0],req[1],'?'];const r=await w.verify(t,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,1).map(e=>({path:e.path,reason:e.reason,}))));if(r.ok&&r.kernel)saveResult(r,here('.work/int-prime-reuse/bertrand-discrete-exponent-proof'))}finally{await w.close()}

}
