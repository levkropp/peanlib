import './primitive-access-stage.mjs';
import {entries,every,impl,conj,pack,lemma,use,request}from'../../tools/calculus.mjs';
import {prover,saveResult,installReplayArtifacts}from'../../tools/prover.mjs';
import{json,here,sha,line}from'../../tools/environment.mjs';
const names=['primitive_dp_history_total','primitive_dp_trace_cell_total','primitive_dp_tuple_cell_unique','primitive_dp_trace_base_value','primitive_dp_trace_step_value'];
const formula=n=>{const e=entries.get(n);return every(e.xs,impl(...e.hs,e.goal))};
const id0='primitive_dp_history_access_bundle';lemma(id0,[],[],conj(...names.map(formula)),pack(...names.map(n=>use(n))));
const pa=json('pa.json'),known=new Set(pa.map(e=>e[0])),req=request(id0);if(req[2][0]==='library')req[2][1]=req[2][1].filter(e=>!known.has(e[0]));const task=['pa',req[1],'?'],id=id0+'_'+sha(line(task)).slice(0,16),worker=prover(pa);try{const res=await worker.verify(task,req,{retainArtifacts:true});if(!res.ok){console.log(res.trial.issues?.map(x=>({reason:x.reason,path:x.path})));throw Error('PA bundle rejected')}const dir=here('.work/primitive-progression-stage',id);saveResult(res,dir);installReplayArtifacts(res,dir);console.log('VERIFIED PA PREREQUISITE',id)}finally{await worker.close()}
