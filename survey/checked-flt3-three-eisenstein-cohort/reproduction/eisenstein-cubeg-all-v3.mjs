import './eisenstein-cubeg-helpers.mjs'
import {entries,request,every,imp,lemma,conj,pack,use} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const names=['ei_cube_graph_total','ei_cube_graph_unique','ei_cube_graph_congr','ei_cube_graph_mul','ei_cube_graph_mul_read','ei_cube_graph_cancel_common','ei_coprime_cube_graph','ei_coprime_square_graph','ei_cube_graph_finish','ei_coprime_cube_graph_factor']
lemma('scope_eisenstein_cubeg_all',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))))
const proof=request('scope_eisenstein_cubeg_all'),task=['pa',proof[1],'?'];const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
