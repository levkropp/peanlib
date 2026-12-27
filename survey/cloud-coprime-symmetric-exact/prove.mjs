import '../../tools/proofs.mjs';
import {vars,lemma,apply,use,request} from '../../tools/calculus.mjs';
import {coprime as C} from '../../tools/graphs.mjs';
import {add,imp,and} from '../../tools/calculus.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [a,b]=vars('a b');
lemma('scope_coprime_alias_symm',[a,b],[C(a,b)],C(b,a),apply('coprime_symm',[a,b]));
lemma('scope_coprime_periodic',[a,b],[],and(imp(C(a,add(b,a)),C(a,b)),imp(C(a,b),C(a,add(b,a)))),use('nat_coprime_add_self_right',a,b));
const worker=prover([]);try{for(const [id,folder] of [['scope_coprime_alias_symm','symm'],['scope_coprime_periodic','periodic']]){const proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length); if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3)}))));continue}let avail=0;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<4500000)await new Promise(r=>setTimeout(r,15000));}while(avail<4500000);const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,4));process.exitCode=1;break}const out='.work/coprime/'+folder;saveResult(r,out);console.log('retained',installReplayArtifacts(r,out));console.log('stock',r.evidence.sha256.task)}}finally{await worker.close()}
