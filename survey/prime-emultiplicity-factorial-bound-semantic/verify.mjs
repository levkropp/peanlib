import {helpers} from './helpers.mjs';import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';import {json,here} from '../../tools/environment.mjs';import fs from 'fs';const w=prover([...json('pa.json'),...helpers]);try{const [id,f,d]=helpers.at(-1),p=here('.work/nat-emultiplicity-factorial121/evidence/'+id);const r=await w.verify(['pa',f,'?'],['pa',f,d],{retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,goal:i.goal}))).slice(0,4000));throw Error("failed")};fs.mkdirSync(here('.work/nat-emultiplicity-factorial121/evidence'),{recursive:true});saveResult(r,p);installReplayArtifacts(r,p);console.log('PA VERIFIED',id)}finally{await w.close()}





