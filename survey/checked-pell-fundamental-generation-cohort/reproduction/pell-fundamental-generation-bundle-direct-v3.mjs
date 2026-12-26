import './pell-fundamental-descent-bounded.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,conj,and,pack,both,use,lemma,lower,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const ns=['pp_pair_zero','pp_pair_total','pp_pair_unique','pp_pair_succ','pp_power_invariant','pp_power_x_positive','pp_power_y_positive']
const form=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
const natFormula=conj(...ns.map(form)),genFormula=form('pf_eq_pow_nonneg')
lemma('scope_pell_fundamental_generation_complete',[],[natFormula,genFormula],and(natFormula,genFormula),both('hyp','hyp'))
const bundles=[{name:'natpower',formula:lower(natFormula),members:ns},{name:'generation',formula:lower(genFormula),members:['pf_eq_pow_nonneg']}]
let a=JSON.parse(fs.readFileSync('.work/pell-power-part-final-checked/task.json','utf8'))[1];for(let i=0;i<4;i++)a=a[2];assert.deepEqual(a,bundles[0].formula)
const p='.work/pell-fundamental-generation-bounded-checked/task.json';if(fs.existsSync(p)){let b=JSON.parse(fs.readFileSync(p,'utf8'))[1];for(let i=0;i<2;i++)b=b[2];assert.deepEqual(b,bundles[1].formula)}
const proof=request('scope_pell_fundamental_generation_complete'),task=['pa',proof[1],'?'];assert.deepEqual(proof[1][1],bundles[0].formula);assert.deepEqual(proof[1][2][1],bundles[1].formula)
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
