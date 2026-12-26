import '../../tools/proofs.mjs';
import {vars,every,imp,gens,intro,lemma,request,apply} from '../../tools/calculus.mjs';
import {coprime as C} from '../../tools/graphs.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [a,b]=vars('a b');
lemma('scope_nat_coprime_relation_symm',[],[],every([a,b],imp(C(a,b),C(b,a))),gens([a,b],intro(apply('coprime_symm',[a,b]))));
const proof=request('scope_nat_coprime_relation_symm'),task=['pa',proof[1],'?'];const worker=prover([]);try{const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues);process.exitCode=1}else{saveResult(r,'.work/nat-coprime-symm150/pa');console.log('checked',r.evidence.sha256.task)}}finally{await worker.close()}
