import '../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {ne,zero,change} from '../tools/order.mjs'
import {distance as D,even as E,modEq as M} from '../tools/graphs.mjs'
import {either} from '../tools/sequence.mjs'
import {iff,forward,reverse} from '../tools/divisibility.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {evenSum,sumEven,fromParity,toParity,modEven,isOdd} from '../tools/even.mjs'
import {toMod} from '../tools/parity.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [a,b,c,d,m,r,u,v,w,z,t]=vars('a b c d m r u v w z t')
const sq=x=>mul(x,x),sum=(...xs)=>xs.reduce((a,b)=>add(a,b)),norm=(...xs)=>sum(...xs.map(sq)),twice=x=>mul(2,x)
const eSq=a=>iff(E(sq(a)),E(a))
lemma('f4_even_square',[a],[],eSq(a),
both(intro(['dne',intro(mp(E(a),'hyp',mp(neg(E(a)),forward(E(sq(a)),either(E(a),E(a)),use('nat_even_mul',a,a)))))]),
intro(reverse(E(sq(a)),either(E(a),E(a)),use('nat_even_mul',a,a),intro('hyp')))))
const paritySq=evenSum(sq(a),sq(b))
const parityAB=both(intro(forward(E(sq(b)),E(b),use('f4_even_square',b),
forward(E(sq(a)),E(sq(b)),paritySq,reverse(E(sq(a)),E(a),use('f4_even_square',a))))),
intro(forward(E(sq(a)),E(a),use('f4_even_square',a),
reverse(E(sq(a)),E(sq(b)),paritySq,reverse(E(sq(b)),E(b),use('f4_even_square',b))))))
lemma('f4_pair_even',[a,b],[E(norm(a,b))],and(E(add(a,b)),M(2,a,b)),
both(sumEven(a,b,parityAB),fromParity(a,b,parityAB)))
const gapEq=(a,b,r)=>eq(add(a,r),b)
lemma('f4_gap_even',[a,b,r],[M(2,a,b),D(a,b,r)],E(r),
cases(E(r),gapEq(a,b,r),modEven(r,msym(2,0,r,apply('nat_mod_eq_add_left_cancel_prime',[2,0,r,a],
[changeM(2,add(a,0),add(a,r),a,b,'hyp','ring',sym())]))),
modEven(r,msym(2,0,r,apply('nat_mod_eq_add_left_cancel_prime',[2,0,r,b],
[changeM(2,add(b,0),add(b,r),b,a,msym(2,a,b),'ring',sym(mp(neg(gapEq(a,b,r)),'hyp')))])))))
const halfIdent=eq(twice(norm(a,b)),add(sq(add(a,b)),sq(r)))
lemma('f4_gap_half_identity',[a,b,r],[D(a,b,r)],halfIdent,
cases(halfIdent,gapEq(a,b,r),rw(b,add(a,r),sym()),
rw(a,add(b,r),sym(mp(neg(gapEq(a,b,r)),'hyp')))))
const twoNZ=intro(mp(eq(0,2),ne(0,2,witness(1)),sym()))
const pairGoal=exists([u,v],eq(norm(a,b),twice(norm(u,v))))
const pEven=apply('f4_pair_even',[a,b])
const pair=obtain(r,D(a,b,r),use('distance_total',a,b),
obtain(u,eq(r,add(u,u)),apply('f4_gap_even',[a,b,r],[right(E(add(a,b)),pEven),'hyp']),
obtain(v,eq(add(a,b),add(v,v)),left(M(2,a,b),pEven),
witnesses([u,v],mulCancel(norm(a,b),twice(norm(u,v)),2,
via(twice(norm(a,b)),'ring',add(sq(add(a,b)),sq(r)),apply('f4_gap_half_identity',[a,b,r]),
add(sq(add(v,v)),sq(add(u,u))),rw(add(a,b),add(v,v),'hyp',rw(r,add(u,u),'hyp')),'ring'),twoNZ)))))
lemma('f4_pair_half',[a,b],[E(norm(a,b))],pairGoal,pair)
const F=norm(a,b,c,d),H=eq(F,twice(m)),halfGoal=exists([u,v,w,z],eq(norm(u,v,w,z),m))
const eF=witness(m,via(twice(m),'hyp','ring'))
const otherEven=(a,b,c,d)=>forward(E(norm(a,b)),E(norm(c,d)),evenSum(norm(a,b),norm(c,d),
change(x=>E(x),F,add(norm(a,b),norm(c,d)),'ring',eF)))
const combine=(a,b,c,d)=>obtainAll([u,v],eq(norm(a,b),twice(norm(u,v))),apply('f4_pair_half',[a,b]),
obtainAll([w,z],eq(norm(c,d),twice(norm(w,z))),apply('f4_pair_half',[c,d],[otherEven(a,b,c,d)]),
witnesses([u,v,w,z],mulCancel(norm(u,v,w,z),m,2,
via(add(twice(norm(u,v)),twice(norm(w,z))),'ring',add(norm(a,b),norm(c,d)),rw(twice(norm(u,v)),norm(a,b),sym(),rw(twice(norm(w,z)),norm(c,d),sym())),
F,'ring',twice(m),'hyp','ring'),twoNZ))))
const noAB=toMod(norm(a,b),2,1,isOdd(norm(a,b)))
const noAC=toMod(norm(a,c),2,1,isOdd(norm(a,c)))
const bcCong=apply('nat_mod_eq_add_left_cancel_prime',[2,sq(b),sq(c),sq(a)],[mtrans(2,norm(a,b),1,norm(a,c),noAB,msym(2,norm(a,c),1,noAC))])
const evenBC=sumEven(sq(b),sq(c),toParity(sq(b),sq(c),bcCong))
lemma('f4_half_exists',[a,b,c,d,m],[H],halfGoal,
cases(halfGoal,E(norm(a,b)),combine(a,b,c,d),
cases(halfGoal,E(norm(a,c)),combine(a,c,b,d),
have(E(norm(b,c)),evenBC,combine(b,c,a,d)))))
const proof=request('f4_half_exists'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
