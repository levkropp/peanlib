import {helpers} from './scale-helpers.mjs';import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';import {json,here} from '../../tools/environment.mjs';import fs,{existsSync,mkdirSync} from 'node:fs';const w=prover([...json('pa.json'),...helpers]);try{let base=here('.work/nat-lucas-compose78/evidence');mkdirSync(base,{recursive:true});for(const id of process.argv.slice(2)){const row=helpers.find(x=>x[0]===id),p=base+'/'+id;if(!row)throw Error('unknown '+id);if(existsSync(p+'/evidence.json'))continue;try{if(existsSync(p)){if(fs.readdirSync(p).length)throw Error('nonempty evidence directory');fs.rmdirSync(p)}let r=await w.verify(['pa',row[1],'?'],['pa',row[1],row[2]],{retainArtifacts:true,receiptMode:'legacy'});if(!r.ok)throw Error(JSON.stringify(r.trial?.issues).slice(0,500));saveResult(r,p);installReplayArtifacts(r,p);console.log('PA VERIFIED',id)}catch(e){console.log('PA MISS',id,String(e).slice(0,600))}}}finally{await w.close()}




