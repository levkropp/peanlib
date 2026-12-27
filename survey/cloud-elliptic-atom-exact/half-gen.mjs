import '../../tools/proofs.mjs';
import {vars,add,mul,eq,lt,imp,and,conj,gens,intros,pack,lemma,apply,request,every,impl,sym,use,via} from '../../tools/calculus.mjs';
import {division as D,quotient as Q} from '../../tools/graphs.mjs';
import {posSucc} from '../../tools/order.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {writeFileSync} from 'node:fs';
const [n,p,u,v,up,vn]=vars('n p u v up vn');
// For normalized signed magnitudes, truncation by positive 2 is the two natural quotient graphs.
// These PA lemmas certify the exact quotient of a double and the sign-reflection relation by uniqueness.
lemma('eds_half_double',[n],[],Q(mul(2,n),2,n),apply('division_quotient',[mul(2,n),2,n,0],[pack(posSucc(1),'ring')]));
lemma('eds_half_swap',[p,n,u,v,up,vn],[Q(p,2,u),Q(n,2,v),Q(n,2,up),Q(p,2,vn)],and(eq(up,v),eq(vn,u)),pack(apply('quotient_unique',[n,2,up,v],['hyp','hyp']),apply('quotient_unique',[p,2,vn,u],['hyp','hyp'])));
const nm='scope_eds_signed_half',rows=[['eds_half_double',[n],[],Q(mul(2,n),2,n)],['eds_half_swap',[p,n,u,v,up,vn],[Q(p,2,u),Q(n,2,v),Q(n,2,up),Q(p,2,vn)],and(eq(up,v),eq(vn,u))]];
lemma(nm,[],[],conj(...rows.map(([,xs,hs,f])=>every(xs,impl(...hs,f)))),pack(...rows.map(([id,xs,hs])=>gens(xs,intros(hs.length,apply(id,xs))))));
const proof=request(nm),task=['pa',proof[1],'?'];
if(process.env.DRAFT){writeFileSync('.work/elliptic-atom/half-task-candidate.json',JSON.stringify(task)+'\n');writeFileSync('.work/elliptic-atom/half-proof-draft.json',JSON.stringify(proof)+'\n');console.log('noncredit half',JSON.stringify(proof).length)}
else if(process.env.VERIFY){const worker=prover([]);try{const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,5));process.exitCode=1}else{let out='.work/elliptic-atom/half-receipt';saveResult(r,out);installReplayArtifacts(r,out);console.log('stock',r.evidence.sha256)}}finally{await worker.close()}}else throw Error('DRAFT or VERIFY');
