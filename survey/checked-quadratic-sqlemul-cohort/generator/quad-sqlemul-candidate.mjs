import '../tools/proofs.mjs'
import {entries,vars,add,mul,eq,le,imp,conj,every,lemma,pack,use,apply,request,have,gap,witness,rw,sym} from '../tools/calculus.mjs'
import {refl,plus,cancel,convert} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,b,c,d,k,l,x,y,z,w]=vars('a b c d k l x y z w');
const cross=(a,b,c,d)=>add(mul(a,d),mul(b,c)),parallel=(a,b,c,d)=>add(mul(a,c),mul(b,d));
lemma('quad_sqle_cross',[a,b,c,d],[le(a,b),le(c,d)],le(cross(a,b,c,d),parallel(a,b,c,d)),gap(k,a,b,gap(l,c,d,witness(mul(k,l),rw(b,add(a,k),sym(),rw(d,add(c,l),sym()))))));
const sc=(a,x)=>mul(mul(a,x),x),L=add(mul(x,w),mul(y,z)),R=add(mul(x,z),mul(mul(d,y),w));const A=sc(1,x),B=sc(d,y),C=sc(1,z),D=sc(d,w),P=sc(1,R),Q=sc(d,L),X=cross(A,B,C,D),Y=parallel(A,B,C,D);
const crossBound=(a,b,c,d)=>apply('quad_sqle_cross',[a,b,c,d]);
const same=(A1,B1,C1,D1)=>cancel(Q,P,X,convert(add(Q,X),add(P,X),add(cross(A1,B1,C1,D1),Q),add(parallel(A1,B1,C1,D1),Q),plus(cross(A1,B1,C1,D1),parallel(A1,B1,C1,D1),Q,Q,crossBound(A1,B1,C1,D1),refl(Q))));
const mixed=(A1,B1,C1,D1)=>cancel(P,Q,Y,convert(add(P,Y),add(Q,Y),add(cross(A1,B1,C1,D1),P),add(parallel(A1,B1,C1,D1),P),plus(cross(A1,B1,C1,D1),parallel(A1,B1,C1,D1),P,P,crossBound(A1,B1,C1,D1),refl(P))));
const vs=[d,x,y,z,w];lemma('quad_sqlemul_0',vs,[le(A,B),le(C,D)],le(Q,P),same(A,B,C,D));lemma('quad_sqlemul_1',vs,[le(A,B),le(D,C)],le(P,Q),mixed(A,B,D,C));lemma('quad_sqlemul_2',vs,[le(B,A),le(C,D)],le(P,Q),mixed(B,A,C,D));lemma('quad_sqlemul_3',vs,[le(B,A),le(D,C)],le(Q,P),same(B,A,D,C));
const names=['quad_sqlemul_0','quad_sqlemul_1','quad_sqlemul_2','quad_sqlemul_3'];const forms=names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))});
lemma('scope_quad_sqlemul_bundle',[],[],conj(...forms),pack(...names.map(k=>use(k))));
const proof=request('scope_quad_sqlemul_bundle'),task=['pa',proof[1],'?'];console.log('claims 4 bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t)}}finally{await worker.close()}
