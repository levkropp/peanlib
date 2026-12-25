import './scope-zeckendorf-gf-helpers.mjs'
import {entries,every,impl,conj,both,use,lemma,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const keys=['fib_total','scope_gf_fib_le','scope_gf_fib_next','scope_gf_search_le','scope_gf_search_lt','scope_gf_search_residue','scope_gf_search_zero','fib_positive','fib_monotone','nat_fib_add_two']
const f=k=>{const r=entries.get(k);return every(r.xs,impl(...r.hs,r.goal))};const pack=ks=>ks.length===1?use(ks[0]):both(use(ks[0]),pack(ks.slice(1)))
const id='scope_zeckendorf',out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});lemma(id,[],[],conj(...keys.map(f)),pack(keys));const worker=prover([])
try {const proof=request(id),res=await worker.verify([...proof.slice(0,2),'?'],proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues?.map(({reason,path})=>({reason,path}))));process.exitCode=1}else{const rec=saveResult(res,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
