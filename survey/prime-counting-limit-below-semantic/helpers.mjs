import {primeCountingBelow as B} from '../../survey/nat-prime-count-surj/count-helpers.mjs';
import {entries,vars,s,le,imp,impl,and,conj,all,every,ex,lemma,use,apply,both,pack,left,right,intro,intros,gen,gens,obtain,invoke,witness} from '../../tools/calculus.mjs';
import {succLe,trans} from '../../tools/order.mjs';
const [k,n,m,x,N,v,u]=vars('threshold witness bound count cutoff value aux');
const lim=shift=>all(k,ex(N,every([n,x],impl(le(N,n),B(shift?n.succ??s(n):n,x),le(k,x)))));
// A witness from complete count surjectivity establishes an eventual lower bound by monotonicity.
const prop=(k,N,shift)=>every([n,x],impl(le(N,n),B(shift?s(n):n,x),le(k,x)));
const base=shift=>obtain(N,B(N,k),use('scope_prime_count_surj_below_value',k),witness(N,gens([n,x],intros(2,invoke([v,u],[B(N,v),B(shift?s(n):n,u)],le(v,u),[k,x],['hyp','hyp'],apply('scope_prime_count_mono_below',[N,shift?s(n):n],[shift?trans(N,n,s(n),'hyp',use('le_succ',n)):'hyp']))))));
lemma('scope_prime_count_eventual_below',[],[],all(k,ex(N,prop(k,N,false))),gen(k,base(false)));
lemma('scope_prime_count_eventual_inclusive',[],[],all(k,ex(N,prop(k,N,true))),gen(k,base(true)));
const labels=['scope_prime_count_total','scope_prime_count_eventual_below','scope_prime_count_eventual_inclusive'];const f=k=>{let r=entries.get(k);return every(r.xs,impl(...r.hs,r.goal))};lemma('scope_prime_count_limit_bundle',[],[],conj(...labels.map(f)),pack(...labels.map(k=>use(k))));
export const helpers=[...entries].map(([k,r])=>[k,r.formula,r.script]);