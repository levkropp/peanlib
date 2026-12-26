import './pell-fundamental-generation-split.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,conj,lower,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const pool={invstep:['pf_inverse_step'],graph:['pp_pair_zero','pp_pair_peel','pp_pair_extend','pp_pair_total','pp_pair_unique','pp_pair_succ'],base:['pf_generation_base'],advance:['pf_generation_advance'],step:['pf_generation_step'],final:['pf_eq_pow_nonneg']}
const dep={base:[],advance:['invstep','graph'],step:['base','advance'],final:['step']}
const f=ns=>lower(conj(...ns.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})))
const p=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'base',id=pool[p][0]
const bundles=dep[p].map(k=>{const x=f(pool[k]);const p=k==='invstep'?'.work/pell-fundamental-descent-step-checked/task.json':k==='graph'?'.work/pell-power-part-graph-input/task.json':'.work/pell-fundamental-generation-part-'+k+'-checked/task.json';if(fs.existsSync(p)){let a=JSON.parse(fs.readFileSync(p,'utf8'))[1];for(let i=0;i<(k==='invstep'?5:k==='graph'?4:dep[k].length);i++){assert.equal(a[0],'imp');a=a[2]}assert.deepEqual(a,x)}return {name:k,formula:x,members:pool[k]}})
const proof=bundles.length?conditionalRequest(id,[],bundles):request(id),task=['pa',proof[1],'?'];let t=proof[1];for(const b of bundles){assert.deepEqual(t[1],b.formula);t=t[2]}assert.deepEqual(t,f(pool[p]))
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(p,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
