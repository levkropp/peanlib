import '../../tools/proofs.mjs';
import {vars,add,mul,eq,conj,lemma,request,pack} from '../../tools/calculus.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [a,b,c,d]=vars('a b c d');
const p=a=>[a,0],n=a=>[0,a],A=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],M=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))],E=(a,b)=>eq(add(a[0],b[1]),add(a[1],b[0]));
const u=add(mul(a,c),mul(3,mul(b,d))),v=add(mul(a,d),mul(b,c));
const r=s=>E(A(M(p(a),p(c)),M(M(p(3),s(b)),s(d))),p(u)),i=s=>E(A(M(p(a),s(d)),M(s(b),p(c))),s(v));
const forms=[r(p),r(n),i(p),i(n),E(p(mul(2,a)),A(p(a),p(a))),E(p(0),A(p(b),n(b)))];
lemma('scope_ll_signed_codes',[a,b,c,d],[],conj(...forms),pack(...forms.map(()=>'ring')));
const proof=request('scope_ll_signed_codes'),task=['pa',proof[1],'?'];const worker=prover([]);try{const R=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!R.ok){console.log(R.trial?.issues?.slice(0,4));process.exitCode=1}else{saveResult(R,'.work/lucas-closed-form157/codes');console.log('checked',R.evidence.sha256.task)}}finally{await worker.close()}
