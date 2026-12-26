import './bernoulli-fold.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request,every,imp,conj,lower} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
const pool={termTotal:'bernoulli_term_total',termUnique:'bernoulli_term_unique',coeffTotal:'bernoulli_coeff_total',coeffUnique:'bernoulli_coeff_unique',empty:'bernoulli_fold_empty',zero:'bernoulli_fold_zero',peel:'bernoulli_fold_peel',snoc:'bernoulli_fold_snoc',total:'bernoulli_fold_total',unique:'bernoulli_fold_unique',prefixF:'bernoulli_term_prefix_forward',prefixB:'bernoulli_term_prefix_back',sumF:'bernoulli_sum_prefix_forward',sumB:'bernoulli_sum_prefix_back'}
const dep={termTotal:['coeffTotal'],termUnique:['coeffUnique'],empty:[],zero:[],peel:[],snoc:[],total:['termTotal','empty','snoc'],unique:['termUnique','zero','peel'],prefixF:[],prefixB:[],sumF:['prefixF'],sumB:['prefixB']}
const p=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'ratio',id=pool[p],b=dep[p].map(k=>{const e=entries.get(pool[k]);return {name:k,members:[pool[k]],formula:e.formula}})
const proof=b.length?conditionalRequest(id,[],b):request(id),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(p,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
