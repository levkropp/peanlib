import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {distance as D} from '../tools/graphs.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [a,b,c,d,x,y,z,w,r0,r1,r2,r3,A,B,t,k,m]=vars('a b c d x y z w r0 r1 r2 r3 A B t k m')
const sq=x=>mul(x,x),sum=(...xs)=>xs.reduce((a,b)=>add(a,b)),norm=(...xs)=>sum(...xs.map(sq)),cross=(a,b)=>mul(2,mul(a,b)),gapEq=(a,b,t)=>eq(add(a,t),b),normGap=(a,b,r)=>eq(add(sq(a),sq(b)),add(sq(r),cross(a,b)))
lemma('f4_gap_sq_left',[A,B,t],[gapEq(A,B,t)],normGap(A,B,t),
via(add(sq(A),sq(add(A,t))),rw(B,add(A,t),sym()),add(sq(t),cross(A,add(A,t))),'ring',rw(add(A,t),B,'hyp')))
lemma('f4_gap_sq',[A,B,t],[D(A,B,t)],normGap(A,B,t),
cases(normGap(A,B,t),gapEq(A,B,t),apply('f4_gap_sq_left',[A,B,t]),
via(add(sq(B),sq(A)),'ring',add(sq(t),cross(B,A)),apply('f4_gap_sq_left',[B,A,t],[mp(neg(gapEq(A,B,t)),'hyp')]),'ring')))
const L=[mul(a,x),sum(mul(a,y),mul(b,x),mul(c,w)),sum(mul(a,z),mul(c,x),mul(d,y)),sum(mul(a,w),mul(b,z),mul(d,x))]
const R=[sum(mul(b,y),mul(c,z),mul(d,w)),mul(d,z),mul(b,w),mul(c,y)]
const rs=[r0,r1,r2,r3],premises=rs.map((r,i)=>D(L[i],R[i],r))
const crossAll=sum(...L.map((l,i)=>cross(l,R[i]))),gapTerms=rs.map((r,i)=>add(sq(r),cross(L[i],R[i]))),squareTerms=L.map((l,i)=>add(sq(l),sq(R[i])))
const S=norm(...rs),Prod=mul(norm(a,b,c,d),norm(x,y,z,w))
const rewriteAll=rs.reduceRight((p,r,i)=>rw(gapTerms[i],squareTerms[i],sym(apply('f4_gap_sq',[L[i],R[i],r])),p),'ring')
lemma('f4_identity',[a,b,c,d,x,y,z,w,...rs],premises,eq(S,Prod),
mp(eq(add(crossAll,S),add(crossAll,Prod)),use('add_left_cancel',S,Prod,crossAll),
via(sum(...gapTerms),'ring',sum(...squareTerms),rewriteAll,'ring')))
const prodGoal=exists(rs,eq(S,Prod))
const exFour=rs.reduceRight((body,r,i)=>obtain(r,D(L[i],R[i],r),use('distance_total',L[i],R[i]),body),witnesses(rs,apply('f4_identity',[a,b,c,d,x,y,z,w,...rs])))
lemma('f4_product_exists',[a,b,c,d,x,y,z,w],[],prodGoal,exFour)
// Four terms each strictly within a half-modulus square sum give quotient < modulus.
const twice=x=>mul(2,x)
const oneBound=x=>leLt(sq(twice(x)),mul(twice(x),m),sq(m),
times(twice(x),twice(x),twice(x),m,refl(twice(x)),weaken(twice(x),m)),
timesLt(twice(x),m,m,m,'hyp',leLt(0,twice(x),m,zero(twice(x)),'hyp'),refl(m)))
lemma('f4_half_square_bound',[m,a],[lt(twice(a),m)],lt(sq(twice(a)),sq(m)),oneBound(a))
const norms=[a,b,c,d].map(x=>sq(twice(x))),mm=sq(m),bnds=[a,b,c,d].map(x=>apply('f4_half_square_bound',[m,x]))
const acc=(i,j)=>i===j?bnds[i]:plusLt(sum(...norms.slice(i,j)),sum(...Array(j-i).fill(mm)),norms[j],mm,acc(i,j-1),weaken(norms[j],mm,bnds[j]))
const fourLT=acc(0,3)
const f4bound=lt(sum(...norms),sum(...Array(4).fill(mm)))
const scaledBound=change(t=>lt(mul(k,mul(4,m)),t),sum(...Array(4).fill(mm)),mul(m,mul(4,m)),'ring',
change(t=>lt(t,sum(...Array(4).fill(mm))),sum(...norms),mul(k,mul(4,m)),
via(mul(4,norm(a,b,c,d)),'ring',mul(4,mul(k,m)),congr(t,mul(4,t),norm(a,b,c,d),mul(k,m)),'ring'),fourLT))
lemma('f4_bound',[a,b,c,d,k,m],[eq(norm(a,b,c,d),mul(k,m)),...([a,b,c,d].map(x=>lt(twice(x),m)))],lt(k,m),
cancelMulLt(k,m,mul(4,m),scaledBound))
const names=['f4_identity','f4_product_exists','f4_bound']
lemma('scope_four_squares_base',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))))
const proof=request('scope_four_squares_base'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
