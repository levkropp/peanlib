import './pell-fundamental-descent.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request,every,imp,conj,pack,use,lemma,lower} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const pool={priorNorm:['pell_general_mul_norm'],basic:['pf_cross','pf_inv_y_nonneg'],order:['pf_inv_x_pos','pf_inv_x_lt_x'],step:['pf_inverse_step'],cancel:['pf_inverse_cancel'],norm:['pf_inverse_normalized_norm'],lt:['pf_inverse_normalized_lt'],forward:['pf_inverse_normalized_forward']}
const p=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'step',ns=pool[p],id=ns[0]
const f=ns=>lower(conj(...ns.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})))
const deps={step:['basic','order','norm','lt','forward'],norm:['priorNorm'],lt:['order'],forward:['cancel'],cancel:[]}
const ps=k=>k==='priorNorm'?'.work/pell-general-normmul-checked/task.json':k==='basic'||k==='order'?'.work/pell-fundamental-inverse-'+k+'-checked/task.json':'.work/pell-fundamental-descent-'+k+'-checked/task.json'
const bundles=deps[p].map(k=>{const a=f(pool[k]);if(fs.existsSync(ps(k))){let prior=JSON.parse(fs.readFileSync(ps(k),'utf8'))[1];for(let i=0;i<(deps[k]??[]).length;i++)prior=prior[2];assert.deepEqual(prior,a)}return {name:k,formula:a,members:pool[k]}})
const proof=bundles.length?conditionalRequest(id,[],bundles):request(id),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
