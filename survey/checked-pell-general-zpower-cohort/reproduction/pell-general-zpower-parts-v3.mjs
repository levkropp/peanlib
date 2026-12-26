import './pell-general-zpowers.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,every,imp,conj,pack,use,lemma,lower,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const pool={graph:['pp_pair_zero','pp_pair_peel','pp_pair_extend','pp_pair_total','pp_pair_unique','pp_pair_succ'],x:['pp_power_x_positive'],y:['pp_power_y_positive'],zx:['zp_x_pos'],zyp:['zp_y_pos'],zyn:['zp_y_neg'],zy0:['zp_y_zero'],final:['zp_x_pos','zp_y_pos','zp_y_neg','zp_y_zero']}
const dep={zx:['graph','x'],zyp:['y'],zyn:['graph','y'],zy0:['graph'],final:['zx','zyp','zyn','zy0']}
const f=ns=>lower(conj(...ns.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})))
const path=k=>k==='graph'?'.work/pell-power-part-graph-input/task.json':k==='x'||k==='y'?'.work/pell-power-part-'+k+'-checked/task.json':'.work/pell-zpower-part-'+k+'-checked/task.json'
const vals=key=>{const want=f(pool[key]);if(fs.existsSync(path(key))){let a=JSON.parse(fs.readFileSync(path(key),'utf8'))[1];let nd=({graph:4,x:3,y:4})[key]??dep[key]?.length??0;for(let i=0;i<nd;i++){assert.equal(a[0],'imp');a=a[2]}assert.deepEqual(a,want,key+' actual target structural equality')}return want}
const part=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'zx',ns=pool[part],id=part==='final'?'scope_pell_zpower':ns[0]
const bundles=dep[part].map(name=>({name,formula:vals(name),members:pool[name]}))
const proof=conditionalRequest(id,[],bundles),task=['pa',proof[1],'?'];let tail=proof[1],premises=[]
for(const b of bundles){assert.equal(tail[0],'imp');assert.deepEqual(tail[1],b.formula);premises.push(b.name);tail=tail[2]}assert.deepEqual(tail,f(ns))
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});for(const [k,v] of [['task',task],['proof',proof],['premises',{part,premises,target:tail}]])fs.writeFileSync(process.argv[2]+'/'+k+'.json',JSON.stringify(v)+'\n');console.log(part,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('part',part,'bytes',JSON.stringify(proof).length,'premises',premises);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,process.argv[2]);console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
