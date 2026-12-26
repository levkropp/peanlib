import './pell-fundamental-signed-monotonic-split.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,conj,lower,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const pool={graph:['pp_pair_zero','pp_pair_peel','pp_pair_extend','pp_pair_total','pp_pair_unique','pp_pair_succ'],nonneg:['pf_power_y_nonnegative'],zyn:['zp_y_neg'],zyp:['zp_y_pos'],zx:['zp_x_pos'],natSigned:['pf_power_y_nat_signed_lt'],pp:['pf_signed_y_pp'],pn:['pf_signed_y_pn'],np:['pf_signed_y_np'],nn:['pf_signed_y_nn'],signed:['pf_signed_y_strict'],unique:['pf_signed_power_unique'],iff:['pf_signed_y_lt_iff'],one:['pf_signed_power_one_iff'],notneg:['pf_signed_power_not_neg']}
const dep={pp:['natSigned'],pn:[],np:['zyn','nonneg'],nn:['graph','natSigned'],signed:['pp','pn','np','nn'],unique:['graph'],iff:['signed','unique'],one:['graph','zyp','zyn'],notneg:['zx']}
const form=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
const f=ks=>lower(conj(...ks.map(form)))
const part=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'signed',id=pool[part][0]
const paths={graph:'.work/pell-power-part-graph-input/task.json',nonneg:'.work/pell-fundamental-monotonic-nonneg-checked/task.json',zyn:'.work/pell-zpower-part-zyn-checked/task.json',zyp:'.work/pell-zpower-part-zyp-checked/task.json',zx:'.work/pell-zpower-part-zx-checked/task.json',natSigned:'.work/pell-fundamental-signed-monotonic-natSigned-checked/task.json'}
const counts={graph:4,nonneg:2,zyn:2,zyp:1,zx:2,natSigned:3}
const bundles=dep[part].map(k=>{const a=f(pool[k]),p=paths[k]??'.work/pell-fundamental-signed-monotonic-'+k+'-checked/task.json';if(fs.existsSync(p)){let b=JSON.parse(fs.readFileSync(p,'utf8'))[1];for(let i=0;i<(counts[k]??dep[k].length);i++)b=b[2];assert.deepEqual(b,a)}return {name:k,formula:a,members:pool[k]}})
const proof=part==='signed'?request('pf_signed_strict_direct'):bundles.length?conditionalRequest(id,[],bundles):request(id),task=['pa',proof[1],'?'];let t=proof[1];for(const b of bundles){assert.deepEqual(t[1],b.formula);t=t[2]}assert.deepEqual(t,f(pool[part]))
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(part,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
