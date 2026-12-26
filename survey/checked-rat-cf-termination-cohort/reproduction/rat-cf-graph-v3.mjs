import './rat-cf-graph.mjs'
import {entries,request,every,imp,lemma,conj,pack,use} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
import fs from 'node:fs'
const names=['cf_step_total','cf_step_positive','cf_pair_zero','cf_pair_extend','cf_pair_total','cf_pair_unique','cf_pair_succ','cf_pair_bound','cf_pair_decrease','cf_pair_terminates']
lemma('scope_rat_cf_euclidean_trace',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))))
const proof=request('scope_rat_cf_euclidean_trace'),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(resolve(process.argv[2],'task.json'),JSON.stringify(task)+'\n');fs.writeFileSync(resolve(process.argv[2],'proof.json'),JSON.stringify(proof)+'\n');process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
