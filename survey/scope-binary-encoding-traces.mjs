import {json,sha,line} from '../tools/environment.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import {resolve,join} from 'node:path';import {mkdirSync} from 'node:fs';
const out=resolve(process.argv[2]);const source='survey/nat-rootlane-bit-parity/evidence/scope_bw_pair_unique';
const task=json(join(source,'task.json')),proof=json(join(source,'proof.json'));
if(proof[2][0]==='library'){const known=new Set(json('pa.json').map(r=>r[0]));proof[2][1]=proof[2][1].filter(r=>!known.has(r[0]))}
const id='binaryencoding_'+sha(line(task)).slice(0,16);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'));
try{const result=await worker.verify(task,proof);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
