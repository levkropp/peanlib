import './faulhaber-bernoulli-spec.mjs'
import {entries,every,imp,and,both,lemma,use} from '../tools/calculus.mjs'
const pf=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((t,h)=>imp(h,t),e.goal))}
for(const [k,t] of [['faulhaber_complete_spec_positive','faulhaber_spec_positive_graph'],['faulhaber_complete_spec_signed','faulhaber_spec_signed_graph']])
 lemma(k,[],[],and(pf('bernoulli_graph_bundle'),pf(t)),both(use('bernoulli_graph_bundle'),use(t)))
