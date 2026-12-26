import './pell-general-zpowers.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,conj,lower} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const ns=['pp_pair_zero','pp_pair_total','pp_pair_unique','pp_pair_succ','pp_power_invariant','pp_power_x_positive','pp_power_y_positive']
const f=lower(conj(...ns.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})))
let actual=JSON.parse(fs.readFileSync('.work/pell-power-part-final-checked/task.json','utf8'))[1]; for(let i=0;i<4;i++){assert.equal(actual[0],'imp');actual=actual[2]}assert.deepEqual(f,actual)
const proof=conditionalRequest('scope_pell_zpower',[],[{name:'natpower',formula:f,members:ns}]),task=['pa',proof[1],'?'];assert.deepEqual(proof[1][1],f)
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
