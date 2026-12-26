import fs from 'node:fs'
import {resolve} from 'node:path'
import {prover,saveResult} from '../tools/prover.mjs'
import assert from 'node:assert/strict'
const old=JSON.parse(fs.readFileSync('.work/flt3-case2-full-checked/task.json'))[1],bridge=JSON.parse(fs.readFileSync('.work/eisenstein-flt3-bridge-input/task.json'))[1],H=bridge[2]
let f=old,d='hyp'
while(f[0]==='and'){d=['right',f[1],d];f=f[2]}
assert.equal(f[0],'imp');assert.deepEqual(f[1],H)
const goal=['imp',old,['imp',H,f[2]]],body=['intro',['intro',['mp',H,d,'hyp']]],task=['pa',goal,'?'],proof=['pa',goal,body]
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(resolve(process.argv[2],'task.json'),JSON.stringify(task)+'\n');fs.writeFileSync(resolve(process.argv[2],'proof.json'),JSON.stringify(proof)+'\n');process.exit(0)}
const w=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const t=Date.now(),r=process.argv.includes('--trial')?await w.attempt(task,proof[2]):await w.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??[]));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-t,r.kernel)}}finally{await w.close()}
