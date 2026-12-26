import {json,here} from '../../tools/environment.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
const p=json('.work/fintype-card-semantic-task.json'),dir=here('.work/fintype-card-semantic-scratch','receipt'),worker=prover(json('pa.json'))
const r=await worker.verify(p.task,[p.task[0],p.task[1],p.proof],{retainArtifacts:true});if(!r.ok)throw Error('PA rejected combined finite bijection certificate')
saveResult(r,dir);installReplayArtifacts(r,dir);console.log(p.id)
