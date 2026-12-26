import {json,sha,line} from '../tools/environment.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {join,resolve} from 'node:path';import {mkdirSync} from 'node:fs';import assert from 'node:assert/strict'
const old='survey/finite-data/partrec-eval-bound/receipt'
const dag=join(process.argv[2],'partrec_eval_free_64443ed8e5bcc73f')
const knownRows=json('pa.json'),known=new Set(knownRows.map(x=>x[0])),custom=new Map(),forms=[],steps=[]
for(const dir of [old,dag]){const task=json(join(dir,'task.json')),proof=json(join(dir,'proof.json'));forms.push(task[1]);const p=proof[2];if(p[0]==='library'){for(const row of p[1])if(!known.has(row[0])){if(custom.has(row[0]))assert.deepEqual(custom.get(row[0]),row);else custom.set(row[0],row)}steps.push(p[2])}else steps.push(p)}
const ast=['and',...forms],proof=['library',[...custom.values()],['both',...steps]],task=['pa',ast,'?'],id='partrec_eval_unbounded_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[3]);mkdirSync(out,{recursive:true});const worker=prover(knownRows)
try{const r=await worker.verify(task,['pa',ast,proof]);if(!r.ok){console.log(JSON.stringify(r.trial.issues));process.exitCode=1}else{saveResult(r,join(out,id));console.log(id)}}finally{await worker.close()}
