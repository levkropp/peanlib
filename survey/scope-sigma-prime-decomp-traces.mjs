import './scope-primefactors-count-traces-helpers.mjs'
import './scope-sigma-coprime-product-traces-helpers.mjs'
import './scope-divisor-primepow-traces-helpers.mjs'
import {entries,conj,every,impl,both,lemma,use,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const ids=['scope_primefactors_count','scope_sigma_coprime_product','scope_divisor_primepow','nat_prime_not_dvd_mul','nat_prime_coprime_iff_not_dvd','nat_coprime_primes','dvd_trans']
const F=id=>{const r=entries.get(id);if(!r)throw Error(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_sigma_prime_decomp';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
