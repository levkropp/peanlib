import './faulhaber-final.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
const id=process.argv.find(x=>x.startsWith('--id='))?.split('=')[1]??'faulhaber_full',ds=process.argv.find(x=>x.startsWith('--deps='))?.slice(7).split(',')??['faulhaber_signed_uniform_total','faulhaber_discrete_difference','faulhaber_polynomial_telescope','faulhaber_poly_total','faulhaber_powers_total'],proof=ds.length?conditionalRequest(id,[],ds.map(k=>({name:k,members:[k],formula:entries.get(k).formula}))):request(id),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(id,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
