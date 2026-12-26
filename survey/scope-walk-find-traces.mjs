import '../tools/proofs.mjs';
import {request} from '../tools/calculus.mjs';
import {json,sha,line} from '../tools/environment.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import {resolve,join} from 'node:path';import {mkdirSync} from 'node:fs';
const base='survey/finite-data/walk-index/receipt';const p=json(base+'/proof.json'),t=json(base+'/task.json');const known=new Set(json('pa.json').map(r=>r[0])),custom=new Map(),forms=[t[1]],proofs=[];
function insert(proof){if(proof[0]==='library'){for(const row of proof[1])if(!known.has(row[0]))custom.set(row[0],row);proofs.push(proof[2])}else proofs.push(proof)}
insert(p[2]);const extra='survey/finite-data/list-sort-insert-core/receipt';forms.push(json(extra+'/task.json')[1]);insert(json(extra+'/proof.json')[2])
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...custom.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='walk_find_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'));
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
