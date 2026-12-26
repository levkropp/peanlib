import {valuation as V,valAt} from './valuation-helpers-next.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,and,imp,impl,every,all,conj,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,absurd} from '../../tools/calculus.mjs';
import {power as P} from '../../tools/graphs.mjs';import {divides as dvd} from '../../tools/sequence.mjs';import {forward,reverse,iff} from '../../tools/divisibility.mjs';
const [p,n,k]=vars('p n k');
const powerDiv=(p,n,k)=>{let x=v('power');return all(x,imp(P(p,k,x),dvd(x,n)))};const valLow=(p,n,k)=>valAt(p,n,e=>le(k,e));
lemma('scope_maxpow_dvd_of_le',[p,n,k],[neg(eq(p,1)),neg(eq(n,0)),valLow(p,n,k)],powerDiv(p,n,k),reverse(powerDiv(p,n,k),valLow(p,n,k),apply('scope_valuation_pow_dvd_iff_ne_one',[p,k,n]),'hyp'));
const fm=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_maxpow_reverse_bundle',[],[],and(fm('beta_append'),fm('scope_maxpow_dvd_of_le')),both(use('beta_append'),use('scope_maxpow_dvd_of_le')));
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_valuation')||id.startsWith('scope_maxpow')).map(([id,r])=>[id,r.formula,r.script]);
