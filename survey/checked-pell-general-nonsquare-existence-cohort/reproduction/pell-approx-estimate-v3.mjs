import './pell-approx-estimate.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request,every,imp,conj,lower} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
const pool={root:'pell_scaled_root_bound',near:'pell_scaled_near',x:'pell_scaled_x_bound',forward:'pell_scaled_norm_forward',reverse:'pell_scaled_norm_reverse',uniform:'pell_scaled_uniform_norm',err:'pell_scaled_err_bound',errstrict:'pell_scaled_err_strict',small:'pell_scaled_small_norm_bounds',ratio:'pell_scaled_small_ratio',unbounded:'pell_unbounded_bounded_norm',dir:'pell_dirichlet_scaled',noratio:'pell_nonsquare_no_ratio'}
const dep={root:[],near:[],x:[],forward:[],reverse:[],uniform:[],err:[],errstrict:[],small:['err','errstrict'],ratio:['small'],unbounded:['root','near','x','forward','reverse','uniform','ratio','dir','noratio']}
const p=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'ratio',id=pool[p],b=dep[p].map(k=>{const e=entries.get(pool[k]);return {name:k,members:[pool[k]],formula:e.formula}})
const proof=b.length?conditionalRequest(id,[],b):request(id),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(p,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
