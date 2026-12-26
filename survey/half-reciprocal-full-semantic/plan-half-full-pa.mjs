import './half-full-pa-graph.mjs'
import {entries,and,pack,lemma,use,request} from '../../tools/calculus.mjs'
import fs from 'node:fs'
const ids=['beta_append','scope_squarefree_decomp_pos','scope_rough_reciprocal_complete_graph','scope_prime_reciprocal_half_complete_graph']
lemma('scope_prime_reciprocal_half_complete_bundle',[],[],ids.map(n=>entries.get(n).formula).reduceRight((b,a)=>and(a,b)),pack(...ids.map(n=>use(n))))
const req=request('scope_prime_reciprocal_half_complete_bundle')
fs.mkdirSync('.work/half-full-pa-build',{recursive:true});fs.writeFileSync('.work/half-full-pa-build/plan.json',JSON.stringify(req))
console.log('proof bytes',JSON.stringify(req).length)
