import './pell-fundamental-monotonic.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,conj,lower,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const pool={graph:['pp_pair_zero','pp_pair_peel','pp_pair_extend','pp_pair_total','pp_pair_unique','pp_pair_succ'],x:['pp_power_x_positive'],y:['pp_power_y_positive'],inv:['pp_power_invariant'],nonneg:['pf_power_y_nonnegative'],succ:['pf_power_y_succ_strict'],strict:['pf_power_y_strict']}
const dep={nonneg:['graph','y'],succ:['graph','x','y','inv','nonneg'],strict:['graph','succ']}
const form=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
const f=ks=>lower(conj(...ks.map(form)))
const p=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'nonneg',id=pool[p][0]
const bundles=dep[p].map(k=>{let a=f(pool[k]);const path=k==='graph'?'.work/pell-power-part-graph-input/task.json':['x','y','inv'].includes(k)?'.work/pell-power-part-'+k+'-checked/task.json':'.work/pell-fundamental-monotonic-'+k+'-checked/task.json';if(fs.existsSync(path)){let b=JSON.parse(fs.readFileSync(path,'utf8'))[1];for(let i=0;i<(({graph:4,x:3,y:4,inv:2})[k]??dep[k].length);i++)b=b[2];assert.deepEqual(b,a)}return {name:k,formula:a,members:pool[k]}})
const proof=conditionalRequest(id,[],bundles),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(p,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
