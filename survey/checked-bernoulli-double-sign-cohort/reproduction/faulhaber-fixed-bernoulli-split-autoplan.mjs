import './faulhaber-fixed-bernoulli.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request,refs} from '../tools/calculus.mjs'
import fs from 'node:fs'
import path from 'node:path'
import {createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const W='.work',h=x=>createHash('sha256').update(x).digest('hex'),digest=x=>h(JSON.stringify(x)),F=new Map(),known=new Map()
for(const [k,v] of entries){const hs=digest(v.formula);if(!F.has(hs))F.set(hs,[]);F.get(hs).push(k)}
function existing(p){const f=path.join(p,'evidence.json');if(!fs.existsSync(f))return;const e=JSON.parse(fs.readFileSync(f,'utf8'));if(e.zeroAxiomDeclarations?.length!==6)return;const task=JSON.parse(fs.readFileSync(path.join(p,'task.json'),'utf8'));for(const k of ['task','proof','replay'])assert.equal(h(fs.readFileSync(path.join(p,k==='replay'?'Replay.lean':k+'.json'))),e.sha256[k]);let q=task[1],opts=[];for(;;){if(F.has(digest(q)))opts.push([q,[...F.get(digest(q))]]);if(q[0]!=='imp')break;q=q[2]}if(!opts.length)return;const [t,ids]=opts[opts.length-1];for(const id of ids){if(!known.has(id)||e.receiptSchema==='peanis/checked-pa/v1')known.set(id,{dir:p,target:t,receipt:e.peanis})}}
for(const d of fs.readdirSync(W))if((d.startsWith('faulhaber-')||d.startsWith('bernoulli-'))&&d.endsWith('-checked')){const p=path.join(W,d);if(fs.existsSync(p)&&fs.statSync(p).isDirectory())existing(p)}
for(const d of fs.readdirSync(path.join(W,'faulhaber-auto-checked'))) {const p=path.join(W,'faulhaber-auto-checked',d);if(fs.statSync(p).isDirectory())existing(p)}
const prior=JSON.parse(fs.readFileSync('.work/bernoulli-release/survey/checked-bernoulli-graph-convolution-cohort/component-index.json','utf8'))
for(const [k,v] of Object.entries(prior)){const t=v.dischargedFormula;for(const id of F.get(digest(t))??[]){if(!known.has(id))known.set(id,{dir:path.dirname(path.join('.work/bernoulli-release',v.evidence_path)),target:t,receipt:v.checkerRevision,priorKey:k})}}
const costs=new Map(),active=new Set(),plan={}
function size(id){if(costs.has(id))return costs.get(id);let v=JSON.stringify(request(id)).length;costs.set(id,v);return v}
function getId(f){const opts=F.get(digest(f));assert.ok(opts?.length,'unknown explicit antecedent '+digest(f));return opts.find(k=>known.has(k))??opts.find(k=>k.startsWith('faulhaber_')||k.startsWith('bernoulli_'))??opts[0]}
function parse(id,proof){let f=proof[1],deps=[];const want=entries.get(id).formula;while(digest(f)!==digest(want)){assert.equal(f[0],'imp',id);deps.push(getId(f[1]));f=f[2]}return deps}
const max=Number(process.env.FAULHABER_SPLIT_BYTES??240000)
function visit(id){if(plan[id])return;if(active.has(id))throw Error('cycle '+id);active.add(id);assert.ok(entries.has(id),id);let rec=known.get(id),deps,proof,dir,bytes
 if(rec){dir=rec.dir;proof=JSON.parse(fs.readFileSync(path.join(dir,'proof.json'),'utf8'));deps=parse(id,proof);bytes=JSON.stringify(proof).length}
 else{
   const direct=request(id);const directSize=JSON.stringify(direct).length;let directRefs=[...refs(entries.get(id).script)];let cuts=[]
   for(const d of directRefs){if(!entries.has(d))continue;if(known.has(d))cuts.push(d);else if(directSize>max&&(d.startsWith('faulhaber_')||d.startsWith('bernoulli_')||size(d)>max/2))cuts.push(d)}
   // Actual fixed antecedents can be used without re-proving their dependencies in this leaf.
   if(directSize>max&&!cuts.length){cuts=directRefs.filter(d=>entries.has(d)&&size(d)>max/3)}
   if(cuts.length)proof=conditionalRequest(id,[],[...new Set(cuts)].map(k=>({name:k,members:[k],formula:entries.get(k).formula})));else proof=direct
   deps=parse(id,proof);bytes=JSON.stringify(proof).length;dir=path.join(W,'faulhaber-fixed-bernoulli-split-inputs',id);fs.mkdirSync(dir,{recursive:true});fs.writeFileSync(path.join(dir,'task.json'),JSON.stringify(['pa',proof[1],'?'])+'\n');fs.writeFileSync(path.join(dir,'proof.json'),JSON.stringify(proof)+'\n')
 }
 for(const d of deps)visit(d)
 plan[id]={dir,actual:!!rec,receipt:rec?.receipt??null,priorKey:rec?.priorKey??null,deps,proofBytes:bytes,targetSha256:digest(entries.get(id).formula),taskSha256:h(fs.readFileSync(path.join(dir,'task.json'))),proofSha256:h(fs.readFileSync(path.join(dir,'proof.json')))};active.delete(id)
 console.log(rec?'ACTUAL':'TODO',id,bytes,deps.length)
}
for (const k of process.argv.slice(2)) visit(k)
fs.writeFileSync(path.join(W,'faulhaber-fixed-bernoulli-split-plan.json'),JSON.stringify(plan)+'\n')
let a=Object.values(plan),b=a.filter(x=>!x.actual);console.log('total',a.length,'actual',a.length-b.length,'TO VERIFY',b.length,'proof bytes remaining',b.reduce((n,x)=>n+x.proofBytes,0),'largest',Math.max(...b.map(x=>x.proofBytes)))
