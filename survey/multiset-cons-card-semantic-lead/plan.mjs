import {json,here,line,sha} from '../../tools/environment.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
const formula=['all',['=',['+',1,['v',0]],['+',['v',0],1]]],task=['pa',formula,'?'],proof=['gen','ring'];
const worker=prover(json('pa.json'));
try{const r=await worker.verify(task,['pa',formula,proof],{retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.map(x=>({reason:x.reason,path:x.path})));throw Error('PA add-one failed')};saveResult(r,here('.work/multiset-cons-card-semantic-lead/receipt'));installReplayArtifacts(r,here('.work/multiset-cons-card-semantic-lead/receipt'));console.log('PA exact',sha(line(task)))}finally{worker.close()}