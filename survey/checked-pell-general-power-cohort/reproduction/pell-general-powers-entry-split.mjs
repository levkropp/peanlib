import './pell-general-powers.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
import {entries,request,every,imp,lemma,conj,pack,use,lower} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const pool={normmul:['pell_general_mul_norm'],product:['pell_general_product_bound','pell_general_x_mul_positive','pell_general_y_mul_positive'],
 zero:['pp_pair_zero'],peel:['pp_pair_peel'],betaappend:['beta_append'],entryback:['array_entry_back'],entrysingle:['rp_entry_single'],traceextend:['pp_trace_extend'],extend:['pp_pair_extend'],
 base0:['pp_pair_zero','pp_pair_peel','pp_pair_extend'], total:['pp_pair_total'], unique:['pp_pair_unique'], succ:['pp_pair_succ'],
 graph:['pp_pair_zero','pp_pair_peel','pp_pair_extend','pp_pair_total','pp_pair_unique','pp_pair_succ'],
 inv:['pp_power_invariant'],x:['pp_power_x_positive'],y:['pp_power_y_positive'],
 final:['pp_pair_zero','pp_pair_total','pp_pair_unique','pp_pair_succ','pp_power_invariant','pp_power_x_positive','pp_power_y_positive']}
const dep={zero:[],peel:[],betaappend:[],entryback:[],entrysingle:[],traceextend:['betaappend','entryback','entrysingle'],extend:['traceextend'],base0:['zero','peel','extend'],total:['base0'],unique:['base0'],succ:['base0','unique'],graph:['base0','total','unique','succ'],inv:['normmul','graph'],x:['graph','inv','product'],y:['graph','inv','x','product'],final:['graph','inv','x','y']}
const f=ns=>lower(conj(...ns.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})))
const path=k=>k==='normmul'?'.work/pell-general-normmul-checked/task.json':k==='product'?'.work/pell-general-product-checked/task.json':'.work/pell-power-part-'+k+'-checked/task.json'
const vals=key=>{const want=f(pool[key]);if(fs.existsSync(path(key))){let a=JSON.parse(fs.readFileSync(path(key),'utf8'))[1];for(const d of dep[key]??[]){assert.equal(a[0],'imp');assert.deepEqual(a[1],f(pool[d]));a=a[2]}assert.deepEqual(a,want,key+' actual target structural equality')}return want}
const part=process.argv.find(x=>x.startsWith('--part='))?.split('=')[1]??'graph',ns=pool[part],id=ns.length===1?ns[0]:'scope_pell_power_part_'+part
if(ns.length>1)lemma(id,[],[],conj(...ns.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...ns.map(k=>use(k))))
const bundles=dep[part].map(name=>({name,formula:vals(name),members:pool[name]}))
const proof=bundles.length?conditionalRequest(id,[],bundles):request(id),task=['pa',proof[1],'?'];let tail=proof[1],premises=[]
for(const b of bundles){assert.equal(tail[0],'imp');assert.deepEqual(tail[1],b.formula);premises.push(b.name);tail=tail[2]}
assert.deepEqual(tail,f(ns))
if(process.argv.includes('--emit')){fs.mkdirSync(process.argv[2],{recursive:true});for(const [k,v] of [['task',task],['proof',proof],['premises',{part,premises,target:tail}]])fs.writeFileSync(resolve(process.argv[2],k+'.json'),JSON.stringify(v)+'\n');console.log(part,JSON.stringify(proof).length);process.exit(0)}
const worker=prover([]);try{console.log('part',part,'bytes',JSON.stringify(proof).length,'premises',premises);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,process.argv.includes('--legacy')?{receiptMode:'legacy'}:{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
