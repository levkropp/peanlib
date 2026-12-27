import './faulhaber-final.mjs'
import './faulhaber-positive.mjs'
import {entries,every,imp,conj,lemma,pack,use,and,both} from '../tools/calculus.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
const bn=['bernoulli_scaled_total','bernoulli_scaled_unique','bernoulli_trace_cell','bernoulli_coeff_ready']
const pf=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((t,h)=>imp(h,t),e.goal))}
lemma('bernoulli_graph_bundle',[],[],conj(...bn.map(pf)),pack(...bn.map(k=>use(k))))
for(const [id,tail] of [['faulhaber_complete_signed','faulhaber_full'],['faulhaber_complete_positive','faulhaber_positive_full']])
 lemma(id,[],[],and(pf('bernoulli_graph_bundle'),pf(tail)),both(use('bernoulli_graph_bundle'),use(tail)))
export function completeRequest(id){
 const tail=id.endsWith('signed')?'faulhaber_full':'faulhaber_positive_full'
 return conditionalRequest(id,[],['bernoulli_graph_bundle',tail].map(k=>({name:k,members:[k],formula:entries.get(k).formula})))
}
