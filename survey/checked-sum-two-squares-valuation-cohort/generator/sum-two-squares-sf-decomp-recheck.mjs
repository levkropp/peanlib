import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const d='.work/sum-two-squares-sf-decomp-recheck-inputs',task=JSON.parse(readFileSync(d+'/task.json')),proof=JSON.parse(readFileSync(d+'/proof.json'))
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,'.work/sum-two-squares-sf-decomp-rechecked');console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
