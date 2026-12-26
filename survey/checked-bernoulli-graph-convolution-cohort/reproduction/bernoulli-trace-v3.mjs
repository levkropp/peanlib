import './bernoulli-trace.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request,every,imp,conj,lower,lemma,impl,pack,use} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
const bn=['bernoulli_scaled_total','bernoulli_scaled_unique','bernoulli_trace_cell','bernoulli_coeff_ready']
const pf=k=>{const e=entries.get(k);return every(e.xs,impl(...e.hs,e.goal))}
lemma('bernoulli_graph_bundle',[],[],conj(...bn.map(pf)),pack(...bn.map(k=>use(k))))
const pool={ready:"bernoulli_coeff_ready",bundle:'bernoulli_graph_bundle',scale:'bernoulli_coeff_factorial_scale',adjacent:'bernoulli_choose_adjacent',rowTotal:'bernoulli_row_total',rowUnique:'bernoulli_row_unique',rowF:'bernoulli_row_prefix_forward',rowB:'bernoulli_row_prefix_back',trace:'bernoulli_trace_total',total:'bernoulli_scaled_total',foldTotal:'bernoulli_fold_total',foldUnique:'bernoulli_fold_unique',sumF:'bernoulli_sum_prefix_forward',sumB:'bernoulli_sum_prefix_back',agree:'bernoulli_trace_agree',unique:'bernoulli_scaled_unique',restrict:'bernoulli_trace_restrict',cell:'bernoulli_trace_cell'}
const dep={bundle:['total','unique','cell','ready'],rowTotal:['foldTotal'],rowUnique:['foldUnique'],rowF:['sumF'],rowB:['sumB'],trace:['rowTotal','rowF'],total:['trace'],agree:['rowUnique','rowF'],unique:['agree'],restrict:[],cell:['restrict']}
const p=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'ratio',id=pool[p],b=dep[p].map(k=>{const e=entries.get(pool[k]);return {name:k,members:[pool[k]],formula:e.formula}})
const proof=b.length?conditionalRequest(id,[],b):request(id),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(p,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
