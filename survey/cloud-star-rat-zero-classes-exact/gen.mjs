import '../../tools/proofs.mjs';
import '../../tools/signed-codes.mjs';
import {vars,lemma,use,request,eq,le,and,conj,every,gens,both,pack} from '../../tools/calculus.mjs';
import {signedEq as SE} from '../../tools/signed-codes.mjs';
import {zero} from '../../tools/order.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [a,p,n,d]=vars('a p n d');
const nat=every([a],eq(a,a));
const int=every([p,n],SE(p,n,p,n));
const rat=every([p,n,d],and(SE(p,n,p,n),eq(d,d)));
lemma('cloud_concrete_identity_bundle',[],[],conj(nat,int,rat),pack(gens([a],'rfl'),gens([p,n],'ring'),gens([p,n,d],both('ring','rfl'))));
lemma('cloud_rat_zero_le_one',[],[],le(0,1),zero(1));
const worker=prover([]);try{for(const id of ['cloud_concrete_identity_bundle','cloud_rat_zero_le_one']){const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000))}while(avail<4500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/classarith7/'+id;saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}finally{await worker.close()}
