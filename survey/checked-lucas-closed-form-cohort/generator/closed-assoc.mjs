import '../../tools/proofs.mjs';
import {vars,add,mul,eq,and,lemma,request,both} from '../../tools/calculus.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [a,b,c,d,e,f]=vars('a b c d e f');
const U=(a,b,c,d)=>add(mul(a,c),mul(3,mul(b,d)));
const V=(a,b,c,d)=>add(mul(a,d),mul(b,c));
lemma('scope_ll_nat_pair_assoc',[a,b,c,d,e,f],[],and(eq(U(U(a,b,c,d),V(a,b,c,d),e,f),U(a,b,U(c,d,e,f),V(c,d,e,f))),eq(V(U(a,b,c,d),V(a,b,c,d),e,f),V(a,b,U(c,d,e,f),V(c,d,e,f)))),both('ring','ring'));
const proof=request('scope_ll_nat_pair_assoc'),task=['pa',proof[1],'?'];const worker=prover([]);try{const R=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!R.ok){console.log(R.trial?.issues?.slice(0,4));process.exitCode=1}else{saveResult(R,'.work/lucas-closed-form157/assoc');console.log('checked',R.evidence.sha256.task)}}finally{await worker.close()}
