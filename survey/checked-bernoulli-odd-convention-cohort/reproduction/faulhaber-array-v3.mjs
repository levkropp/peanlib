import './faulhaber-array.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const p=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'scale',id='faulhaber_array_'+p,proof=request(id),task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
