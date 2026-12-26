import '../../tools/proofs.mjs';
import {entries,vars,eq,conj,all,every,impl,lemma,use,both,apply,congr,via,sym} from '../../tools/calculus.mjs';
import {change} from '../../tools/order.mjs';import {gcd as G} from '../../tools/graphs.mjs';import {divides as D} from '../../tools/sequence.mjs';
const [a,b,g,x,y,z,k]=vars('strongA strongB strongG strongX strongY strongZ strongK');
lemma('scope_strong_dvd_gcd_eq',[a,b,g],[G(a,b,g),D(a,b)],eq(g,a),apply('gcd_unique',[a,b,g,a],['hyp',apply('gcd_of_dvd',[a,b],['hyp'])]));
lemma('scope_strong_dvd_gcd_output',[x,y,z],[G(x,y,z),eq(z,x)],D(x,y),change(k=>D(k,y),z,x,'hyp',apply('gcd_dvd_right',[x,y,z],['hyp'])));
const labs=['scope_strong_dvd_gcd_eq','scope_strong_dvd_gcd_output','gcd_self','gcd_unique'];const f=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};
lemma('scope_strong_dvd_bundle',[],[],conj(...labs.map(f)),labs.map(id=>use(id)).reduceRight((b,a)=>both(a,b)));
export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);

