import '../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {ne,zero,change} from '../tools/order.mjs'
import {distance as D,even as E,modEq as M,quotient as Q} from '../tools/graphs.mjs'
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

const [xp,xn,yp,yn,ds,ss,qd,qs,A,B]=vars('xp xn yp yn diffabs sumabs diffhalf sumhalf A B')
const X=add(xp,xn),Y=add(yp,yn),Ls=add(xp,yp),Rs=add(xn,yn),Ld=add(xp,yn),Rd=add(xn,yp)
const cross=(x,y)=>mul(2,mul(x,y)),gnorm=(A,B,t)=>eq(add(sq(A),sq(B)),add(sq(t),cross(A,B)))
lemma('f4_signed_gap_sq_left',[A,B,t],[gapEq(A,B,t)],gnorm(A,B,t),
via(add(sq(A),sq(add(A,t))),rw(B,add(A,t),sym()),add(sq(t),cross(A,add(A,t))),'ring',rw(add(A,t),B,'hyp')))
lemma('f4_signed_gap_sq',[A,B,t],[D(A,B,t)],gnorm(A,B,t),
cases(gnorm(A,B,t),gapEq(A,B,t),apply('f4_signed_gap_sq_left',[A,B,t]),
via(add(sq(B),sq(A)),'ring',add(sq(t),cross(B,A)),apply('f4_signed_gap_sq_left',[B,A,t],[mp(neg(gapEq(A,B,t)),'hyp')]),'ring')))
const Splus=add(add(sq(Ls),sq(Rs)),add(sq(Ld),sq(Rd))),C=add(cross(Ls,Rs),cross(Ld,Rd)),cor=mul(8,add(mul(xp,xn),mul(yp,yn)))
const normal=[eq(mul(xp,xn),0),eq(mul(yp,yn),0)]
const zeroCor=rw(mul(xp,xn),0,'hyp',rw(mul(yp,yn),0,'hyp'))
lemma('f4_signed_half_identity',[xp,xn,yp,yn,ds,ss],[...normal,D(Ld,Rd,ds),D(Ls,Rs,ss)],eq(add(sq(ds),sq(ss)),twice(norm(X,Y))),
mp(eq(add(C,add(sq(ds),sq(ss))),add(C,twice(norm(X,Y)))),use('add_left_cancel',add(sq(ds),sq(ss)),twice(norm(X,Y)),C),
via(add(add(sq(ss),cross(Ls,Rs)),add(sq(ds),cross(Ld,Rd))),'ring',Splus,
rw(add(sq(ss),cross(Ls,Rs)),add(sq(Ls),sq(Rs)),sym(apply('f4_signed_gap_sq',[Ls,Rs,ss])),rw(add(sq(ds),cross(Ld,Rd)),add(sq(Ld),sq(Rd)),sym(apply('f4_signed_gap_sq',[Ld,Rd,ds])))),
add(Splus,cor),rw(cor,0,zeroCor),'ring')))
const H=eq(twice(m),norm(X,Y)),ES=E(add(X,Y))
const actualEven=witness(m,via(twice(m),sym(),'ring'))
const evenSumXY=left(M(2,X,Y),apply('f4_pair_even',[X,Y],[actualEven]))
const sameM=(L,R)=>fromParity(L,R,evenSum(L,R,change(t=>E(t),add(X,Y),add(L,R),'ring','hyp')))
const ed=apply('f4_gap_even',[Ld,Rd,ds],[sameM(Ld,Rd),'hyp']),es=apply('f4_gap_even',[Ls,Rs,ss],[sameM(Ls,Rs),'hyp'])
const halfExact=(n,q)=>invoke([t],[Q(n,2,t)],eq(twice(t),n),[q],['hyp'],apply('nat_two_mul_div_two_of_even',[n],['hyp']))
const dhalf=eq(twice(qd),ds),shalf=eq(twice(qs),ss)
const result=eq(m,norm(qd,qs))
const fourNZ=intro(mp(eq(0,4),ne(0,4,witness(3)),sym()))
const scaledResult=mulCancel(m,norm(qd,qs),4,
via(twice(twice(m)),'ring',twice(norm(X,Y)),congr(t,twice(t),twice(m),norm(X,Y),'hyp'),
add(sq(ds),sq(ss)),sym(apply('f4_signed_half_identity',[xp,xn,yp,yn,ds,ss])),
add(sq(twice(qd)),sq(twice(qs))),rw(ds,twice(qd),sym(),rw(ss,twice(qs),sym())),'ring'),fourNZ)
lemma('f4_signed_halves',[m,xp,xn,yp,yn,ds,ss,qd,qs],[H,...normal,D(Ld,Rd,ds),D(Ls,Rs,ss),Q(ds,2,qd),Q(ss,2,qs)],
conj(dhalf,shalf,result),
have(ES,evenSumXY,have(E(ds),ed,have(E(ss),es,have(dhalf,halfExact(ds,qd),have(shalf,halfExact(ss,qs),pack('hyp','hyp',scaledResult)))))))
const proof=request('f4_signed_halves'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
