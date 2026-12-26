import '../tools/proofs.mjs'
import {entries,every,impl,conj,pack,lemma,request,use} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {resolve,join} from 'node:path'
const ids=['matrix_selector','matrix_join','matrix_address']
const F=id=>{const d=entries.get(id);return every(d.xs,impl(...d.hs,d.goal))}
const bundle='scope_matrix_selector_bundle';lemma(bundle,[],[],conj(...ids.map(F)),pack(...ids.map(x=>use(x))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='matrix_select_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
