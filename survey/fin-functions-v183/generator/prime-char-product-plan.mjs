import fs from 'node:fs';import 'file:///C:/Users/Med/peanlib/tools/proofs.mjs';
import {entries,vars,v,mul,eq,lt,neg,and,conj,ex,both,pack,intro,left,right,obtain,lemma,use,apply,request} from 'file:///C:/Users/Med/peanlib/tools/calculus.mjs';
import {modEq as M,coprime as C,gcd as G,lcm as L} from 'file:///C:/Users/Med/peanlib/tools/graphs.mjs';
import {divides as dvd,prime as Pr} from 'file:///C:/Users/Med/peanlib/tools/sequence.mjs';import {iff,forward,reverse} from 'file:///C:/Users/Med/peanlib/tools/divisibility.mjs';import {change} from 'file:///C:/Users/Med/peanlib/tools/order.mjs';import {flipC} from 'file:///C:/Users/Med/peanlib/tools/coprime.mjs';import {primeC} from 'file:///C:/Users/Med/peanlib/tools/prime.mjs';import {dividesThrough} from 'file:///C:/Users/Med/peanlib/tools/euclid.mjs';
const [p,n,g,i,a,b,l]=vars('charPrime charResidue charGcd charInverse charA charB charLcm');
const cp=primeC(p,n,'hyp','hyp');const cn=flipC(p,n,cp);
const g1=forward(C(n,p),eq(g,1),apply('coprime_iff_gcd_one',[n,p,g]),cn);
lemma('scope_prime_characteristic_inverse',[p,n],[Pr(p),neg(dvd(p,n))],ex(i,M(p,mul(n,i),1)),obtain(g,G(n,p,g),use('gcd_total',n,p),apply('bezout_mod',[n,p,1],[change(t=>G(n,p,t),g,1,g1,'hyp'),apply('nat_prime_pos',[p])])));
lemma('scope_lcm_char_dvd',[a,b,l,n],[L(a,b,l)],iff(dvd(l,n),and(dvd(a,n),dvd(b,n))),both(intro(both(dividesThrough(a,l,n,apply('dvd_lcm_left',[a,b,l]),'hyp'),dividesThrough(b,l,n,apply('dvd_lcm_right',[a,b,l]),'hyp'))),intro(apply('lcm_dvd',[a,b,l,n],[left(dvd(b,n)),right(dvd(a,n))]))));
const ids=['scope_prime_characteristic_inverse','dvd_antisymm','nat_prime_eq_one_or_self_of_dvd','dvd_lcm_left','dvd_lcm_right','lcm_dvd','nat_mod_eq_zero_iff_dvd'];lemma('scope_prime_characteristic_product_bundle',[],[],conj(...ids.map(n=>entries.get(n).formula)),pack(...ids.map(n=>use(n))));
const proof=request('scope_prime_characteristic_product_bundle');fs.mkdirSync('.work/prime-char-product-plan',{recursive:true});fs.writeFileSync('.work/prime-char-product-plan/plan.json',JSON.stringify(proof));console.log('full prime inverse and characteristic product PA proof bytes',JSON.stringify(proof).length);


