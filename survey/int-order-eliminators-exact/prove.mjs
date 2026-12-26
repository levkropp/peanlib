import '../../tools/proofs.mjs';
import {vars,v,s,add,eq,lt,le,ex,gen,intro,lemma,request,gap,witness,via,pack,use,every,conj,imp} from '../../tools/calculus.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [a,b,c,d,n]=vars('a b c d n');
const L=add(a,d),R=add(b,c);
lemma('signed_le_gap',[a,b,c,d],[le(L,R)],ex(n,eq(add(add(a,n),d),R)),gap(n,L,R,witness(n,via(add(L,n),'ring','hyp'))));
lemma('signed_lt_gap',[a,b,c,d],[lt(L,R)],ex(n,eq(add(add(a,s(n)),d),R)),gap(n,s(L),R,witness(n,via(add(s(L),n),'ring','hyp'))));
lemma('scope_signed_order_eliminable_gap',[],[],conj(every([a,b,c,d],imp(le(L,R),ex(n,eq(add(add(a,n),d),R)))),every([a,b,c,d],imp(lt(L,R),ex(n,eq(add(add(a,s(n)),d),R))))),pack(use('signed_le_gap'),use('signed_lt_gap')));
const proof=request('scope_signed_order_eliminable_gap'),task=['pa',proof[1],'?'];const worker=prover([]);try{const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues);process.exitCode=1}else{saveResult(r,'.work/int-order-elim146/pa');console.log('checked',r.evidence.sha256.task)}}finally{await worker.close()}
