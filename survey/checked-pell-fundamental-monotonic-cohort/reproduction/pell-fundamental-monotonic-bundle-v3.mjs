import './pell-fundamental-signed-monotonic-split.mjs'
import {entries,every,imp,conj,pack,lemma,lower,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const natNames=['pp_pair_zero','pp_pair_total','pp_pair_unique','pp_pair_succ','pp_power_invariant','pp_power_x_positive','pp_power_y_positive']
const names=['pf_signed_y_strict','pf_signed_y_lt_iff','pf_signed_power_one_iff','pf_signed_power_not_neg']
const form=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
const forms=[conj(...natNames.map(form)),...names.map(form)]
lemma('scope_pell_fundamental_monotonic_complete',[],forms,conj(...forms),pack(...forms.map(()=> 'hyp')))
const proof=request('scope_pell_fundamental_monotonic_complete'),task=['pa',proof[1],'?'];let t=proof[1];for(const f of forms){assert.deepEqual(t[1],lower(f));t=t[2]}assert.deepEqual(t,lower(conj(...forms)))
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
