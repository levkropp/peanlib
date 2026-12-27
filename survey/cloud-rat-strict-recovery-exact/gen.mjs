import '../../tools/proofs.mjs';
import {vars,eq,add,mul,lt,via,lemma,request,neg,intro,mp,sym} from '../../tools/calculus.mjs';
import {mulCancel} from '../../tools/mod-cancel.mjs';
import {ne} from '../../tools/order.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [a,b,k]=vars('a b k');
lemma('scope_rat_domain_natural_cancel',[a,b,k],[neg(eq(k,0)),eq(mul(a,k),mul(b,k))],eq(a,b),mulCancel(a,b,k,'hyp','hyp'));
const id='scope_rat_domain_natural_cancel',proof=request(id),task=['pa',proof[1],'?'];const worker=prover([]);try{
if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,4)}))));}
else if(process.env.VERIFY){let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<7500000)await new Promise(r=>setTimeout(r,15000))}while(avail<7500000);const res=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!res.ok){console.log(res.trial?.issues?.slice(0,4));process.exitCode=1}else{const out='.work/rat-recovery/'+id;saveResult(res,out);console.log('retained',installReplayArtifacts(res,out));console.log('stock',res.evidence.sha256.task)}}
else throw Error('explicit mode required')
}finally{await worker.close()}
