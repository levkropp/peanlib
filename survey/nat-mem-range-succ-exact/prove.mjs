import '../../tools/proofs.mjs';
import {vars,v,s,eq,lt,imp,and,all,ex,gen,intro,pack,both,sym,obtain,witness,lemma,request} from '../../tools/calculus.mjs';
import {iff} from '../../tools/divisibility.mjs';
import {posSucc,posPred,change} from '../../tools/order.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [n,m]=vars('n m');
lemma('scope_nat_mem_range_succ',[n],[],iff(ex(m,eq(s(m),n)),lt(0,n)),both(intro(obtain(m,eq(s(m),n),'hyp',change(t=>lt(0,t),s(m),n,'hyp',posSucc(m)))),intro(obtain(m,eq(n,s(m)),posPred(n,'hyp'),witness(m,sym())))));
const proof=request('scope_nat_mem_range_succ'),task=['pa',proof[1],'?'];const worker=prover([]);try {const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues);process.exitCode=1}else{saveResult(r,'.work/nat-range-succ145/pa');console.log('checked',r.evidence.sha256.task)}}finally{await worker.close()}
