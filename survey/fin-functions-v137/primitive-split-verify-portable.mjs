// Re-run the exact selected component drafts with the released stock checker.
// Usage from repo root: node survey/fin-functions-v137/primitive-split-verify-portable.mjs <v2|v7cancel|v8projected> <legacy|checked> <keys...>
import {mkdirSync,existsSync,readFileSync} from 'node:fs';
import {prover,saveResult} from '../../tools/prover.mjs';
import {sha,here,json} from '../../tools/environment.mjs';
const [version,mode,...keys]=process.argv.slice(2);if(!['v2','v7cancel','v8projected'].includes(version)||!['legacy','checked'].includes(mode)||!keys.length)throw Error('choose explicit generator and official receipt mode');
const base=here('.work/primitive-progress-split-inputs-'+version),out=here('.work/primitive-progress-split-checked');mkdirSync(out,{recursive:true});
const manifest=JSON.parse(readFileSync(new URL('./split-input-manifest.json',import.meta.url),'utf8'));
const worker=prover(json('pa.json'));try{for(const key of keys){const row=manifest.components[key];if(!row||row.selectedDraft!==version)throw Error('wrong selected draft '+key);const taskText=readFileSync(base+'/'+key+'.task.json','utf8'),proofText=readFileSync(base+'/'+key+'.proof.json','utf8');if(sha(taskText)!==row.taskSHA256||sha(proofText)!==row.proofSHA256)throw Error('frozen task or draft bytes differ '+key);if(existsSync(out+'/'+key))throw Error('immutable output exists '+key);const opts=mode==='checked'?{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'}:{receiptMode:'legacy'};const r=await worker.verify(JSON.parse(taskText),JSON.parse(proofText),opts);if(!r.ok)throw Error('released stock checker rejected '+key);saveResult(r,out+'/'+key);console.log('stock verified',key,r.evidence.sha256.task,r.evidence.sha256.proof)}}finally{await worker.close()}

