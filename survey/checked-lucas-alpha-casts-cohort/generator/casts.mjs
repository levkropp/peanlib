import '../../tools/proofs.mjs';import '../../tools/division.mjs';
import {vars,add,mul,eq,every,impl,and,conj,lemma,request,pack,use} from '../../tools/calculus.mjs';
import {remainder as R} from '../../tools/graphs.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [a,b,c,d,n,m,x,y]=vars('a b c d n m x y');
const A=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],M=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))],E=(a,b)=>eq(add(a[0],b[1]),add(a[1],b[0]));
const p=n=>[n,0],u=[a,b],v=[c,d],product=M(u,v);
const real=E(product,A(product,M(M(p(3),p(0)),p(0))));
const imag=E(p(0),A(M(u,p(0)),M(p(0),v)));
lemma('scope_ll_cast_product_coordinates',[a,b,c,d],[],and(real,imag),pack('ring','ring'));
const F=every([a,b,c,d],and(real,imag)),G=every([n,m,x,y],impl(R(n,m,x),R(n,m,y),eq(x,y)));
lemma('scope_ll_cast_bundle',[],[],and(F,G),pack(use('scope_ll_cast_product_coordinates'),use('remainder_unique')));
const proof=request('scope_ll_cast_bundle'),task=['pa',proof[1],'?'];const worker=prover([]);try{const R=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!R.ok){console.log(R.trial?.issues?.slice(0,4));process.exitCode=1}else{saveResult(R,'.work/lucas-alpha-cast158/casts');console.log('checked',R.evidence.sha256.task)}}finally{await worker.close()}
