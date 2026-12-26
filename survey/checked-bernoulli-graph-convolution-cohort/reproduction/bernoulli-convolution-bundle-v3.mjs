import './bernoulli-convolution.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request,every,imp,conj,lower,lemma,pack,use,and,both} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
const bn=['bernoulli_scaled_total','bernoulli_scaled_unique','bernoulli_trace_cell','bernoulli_coeff_ready']
const pf=k=>{const e=entries.get(k);return every(e.xs,impChain(e.hs,e.goal))}
const impChain=(hs,g)=>hs.reduceRight((t,h)=>imp(h,t),g)
lemma('bernoulli_graph_bundle',[],[],conj(...bn.map(pf)),pack(...bn.map(k=>use(k))))
lemma('bernoulli_convolution_bundle',[],[],and(pf('bernoulli_graph_bundle'),pf('bernoulli_convolution')),both(use('bernoulli_graph_bundle'),use('bernoulli_convolution')))
const id='bernoulli_convolution_bundle',deps=['bernoulli_graph_bundle','bernoulli_convolution'],proof=conditionalRequest(id,[],deps.map(k=>({name:k,members:[k],formula:entries.get(k).formula}))),task=['pa',proof[1],'?']
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});fs.writeFileSync(process.argv[2]+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.argv[2]+'/proof.json',JSON.stringify(proof)+'\n');console.log(JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
