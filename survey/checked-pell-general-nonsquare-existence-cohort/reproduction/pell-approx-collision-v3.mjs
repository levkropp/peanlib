import './pell-approx-collision.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request,every,imp,conj,lower} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
const pool={record:'pell_interval_record_total',label:'pell_interval_record_label_bound',table:'pell_approx_record_table',collision:'pell_interval_collision',total:'pell_interval_total',base:'pell_interval_base_bound',cube:'pell_interval_cube',next:'pell_interval_next_bound',unbounded:'pell_unbounded_bounded_norm',norm:'pell_approx_norm_code',bound:'pell_label_bound',duplicate:'pell_finite_duplicate',mono:'pell_interval_mono',strict:'pell_interval_strict',unique:'pell_interval_unique',inj:'pell_label_inj',same:'pell_approx_same_norm_residue'}
const dep={record:['total','base','cube','next','unbounded','norm'],label:['bound'],table:[],collision:['record','label','table','duplicate'],mono:['strict','unique'],same:['mono','collision','inj']}
const p=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'ratio',id=pool[p],b=dep[p].map(k=>{const e=entries.get(pool[k]);return {name:k,members:[pool[k]],formula:e.formula}})
const proof=b.length?conditionalRequest(id,[],b):request(id),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(p,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
