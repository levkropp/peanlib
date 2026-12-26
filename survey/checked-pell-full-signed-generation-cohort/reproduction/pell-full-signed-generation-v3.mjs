import './pell-full-signed-generation.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,conj,lower,request,and,both,lemma} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const form=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
const natNames=['pp_pair_zero','pp_pair_total','pp_pair_unique','pp_pair_succ','pp_power_invariant','pp_power_x_positive','pp_power_y_positive']
const formula=k=>k==='natpower'?conj(...natNames.map(form)):form(k)
const part=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'signed'
let proof;
if(part==='signed'){
 const keys=['generation','variant'];const names=['pf_eq_pow_nonneg','pell_positive_variant'],paths=['.work/pell-fundamental-generation-part-final-checked/task.json','.work/pell-positive-variant-checked/task.json']
 const bundles=keys.map((k,i)=>{let a=JSON.parse(fs.readFileSync(paths[i],'utf8'))[1];if(i===0)a=a[2];assert.deepEqual(a,lower(form(names[i])));return {name:k,formula:a,members:[names[i]]}})
 proof=conditionalRequest('pf_signed_generation',[],bundles)
}else{
 const nat=formula('natpower'),signed=formula('pf_signed_generation')
 let a=JSON.parse(fs.readFileSync('.work/pell-power-part-final-checked/task.json','utf8'))[1];for(let i=0;i<4;i++)a=a[2];assert.deepEqual(a,lower(nat))
 const p='.work/pell-full-signed-generation-signed-checked/task.json';if(fs.existsSync(p)){let b=JSON.parse(fs.readFileSync(p,'utf8'))[1];for(let i=0;i<2;i++)b=b[2];assert.deepEqual(b,lower(signed))}
 lemma('scope_pell_signed_generation_complete',[],[nat,signed],and(nat,signed),both('hyp','hyp'));proof=request('scope_pell_signed_generation_complete')
}
const task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
