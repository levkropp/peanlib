import {json,sha,line} from '../tools/environment.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import {resolve,join} from 'node:path';import {mkdirSync} from 'node:fs';import assert from 'node:assert/strict';
const dirs=['survey/finite-data/list-sort-insert-core/receipt','survey/finite-data/function-iterate-arithmetic/receipt'];
const known=new Set(json('pa.json').map(r=>r[0])),custom=new Map(),forms=[],proofs=[];
for(const path of dirs){const t=json(path+'/task.json'),p=json(path+'/proof.json')[2];forms.push(t[1]);if(p[0]==='library'){for(const row of p[1])if(!known.has(row[0])){if(custom.has(row[0]))assert.deepEqual(custom.get(row[0]),row);else custom.set(row[0],row)}proofs.push(p[2])}else proofs.push(p)}
const ast=['and',...forms],proof=['library',[...custom.values()],['both',...proofs]],task=['pa',ast,'?'],id='streamtake_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'));
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
