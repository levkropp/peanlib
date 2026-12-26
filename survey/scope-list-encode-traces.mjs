import {json,sha,line} from '../tools/environment.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import {resolve,join} from 'node:path';import {mkdirSync} from 'node:fs';import assert from 'node:assert/strict';
const root='survey/nat-rootlane-pairing/evidence';
const names=['scope_pair_unpair_pair','scope_pair_pair_unpair','scope_pair_unpair_bounds','scope_pair_pair_bounds'];
const known=new Set(json('pa.json').map(r=>r[0])),custom=new Map(),forms=[],proofs=[];
for(const name of names){const task=json(join(root,name,'task.json')),proof=json(join(root,name,'proof.json'));forms.push(task[1]);const p=proof[2];if(p[0]==='library'){for(const row of p[1])if(!known.has(row[0])){if(custom.has(row[0]))assert.deepEqual(custom.get(row[0]),row);else custom.set(row[0],row)}proofs.push(p[2])}else proofs.push(p)}
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...custom.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='listencode_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'));
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
