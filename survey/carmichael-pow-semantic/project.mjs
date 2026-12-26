import fs from 'node:fs';
import {prover,saveResult} from '../../tools/prover.mjs';
const full=JSON.parse(fs.readFileSync('survey/checked-euler-totient-cohort/evidence/task.json','utf8'))[1],target=full[2][1];
const task=['pa',['imp',full,target],'?'],draft=['pa',task[1],['intro',['left',full[2][2],['right',full[1],'hyp']]]];
const worker=prover([]);try{const r=await worker.verify(task,draft,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial?.issues??r.trial));process.exitCode=1}else{saveResult(r,'.work/nat-carmichael138/project');console.log('checked projection',r.evidence.sha256.task)}}finally{await worker.close()}
