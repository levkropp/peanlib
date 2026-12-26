import {valuation as V} from '../../survey/nat-valuation-more/valuation-helpers-next.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,lemma,use,apply,both,pack,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,witnesses,absurd,rw} from '../../tools/calculus.mjs';import {coprime as C} from '../../tools/graphs.mjs';import {flipC} from '../../tools/coprime.mjs';
const [a,b,c,d]=vars('a b c d');
const cross=eq(mul(a,d),mul(c,b));
const c1=apply('coprime_fraction_unique',[a,b,d,c],['hyp',flipC(c,d),via(mul(c,b),'hyp','ring')]);
const c2=apply('coprime_fraction_unique',[b,a,c,d],[flipC(a,b),'hyp',via(mul(c,b),'ring',mul(a,d),sym(),'ring')]);
lemma('scope_norm_reduced_cross_unique',[a,b,c,d],[C(a,b),C(c,d),cross],and(eq(a,c),eq(b,d)),both(c1,c2));
const labels=['scope_valuation_val_mul_prime','scope_valuation_val_unique','power_total','power_add_exponents','scope_norm_reduced_cross_unique'];const Fm=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_padic_norm_product_bundle',[],[],conj(...labels.map(Fm)),pack(...labels.map(id=>use(id))));export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);