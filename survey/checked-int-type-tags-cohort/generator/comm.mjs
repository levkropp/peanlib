import '../../tools/proofs.mjs';
import {vars,add,mul,eq,lemma,request} from '../../tools/calculus.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [a,b,c,d]=vars('a b c d');
lemma('scope_signed_coordinate_mul_comm',[a,b,c,d],[],eq(add(add(mul(a,c),mul(b,d)),add(mul(d,a),mul(c,b))),add(add(mul(b,c),mul(a,d)),add(mul(c,a),mul(d,b)))),'ring');
const proof=request('scope_signed_coordinate_mul_comm'),task=['pa',proof[1],'?'];const worker=prover([]);try{const R=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!R.ok){console.log(R.trial?.issues?.slice(0,4));process.exitCode=1}else{saveResult(R,'.work/int-type-tags161/comm');console.log('checked',R.evidence.sha256.task)}}finally{await worker.close()}
