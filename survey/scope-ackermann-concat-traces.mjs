import {entries} from '../tools/calculus.mjs'
import './ackermann-concat.mjs'
import {json,sha,line} from '../tools/environment.mjs';import {prover,saveResult} from '../tools/prover.mjs';import {resolve,join} from 'node:path';import {mkdirSync} from 'node:fs';
const row=entries.get('ack_concat_code'),ast=row.formula,known=new Set(json('pa.json').map(r=>r[0]));
const custom=[...entries].filter(([k])=>!known.has(k)&&k!=='ack_concat_code').map(([k,r])=>[k,r.formula,r.script])
const task=['pa',ast,'?'],proof=['pa',ast,['library',custom,row.script]],id='ackconcat_'+sha(line(task)).slice(0,16),out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'));try{const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({claim,goal,path,reason})=>({claim,goal,path,reason}))));process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
