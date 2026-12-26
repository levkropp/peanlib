import '../../../tools/proofs.mjs'
import {entries,vars,v,eq,lt,le,neg,and,conj,pack,lemma,request,use,apply,mp,intro,both,unpack,cases,sym} from '../../../tools/calculus.mjs'
import {divides as dvd,prime as Pr,either} from '../../../tools/sequence.mjs'
import {iff} from '../../../tools/divisibility.mjs'
import {bound,nonunitDvd} from '../../../tools/prime.mjs'
import {refl,ne,weaken,change} from '../../../tools/order.mjs'
import {selfDvd} from '../../../tools/euclid.mjs'
import fs from 'node:fs'
const [p,d]=vars('divisorPrime divisorCandidate')
const proper=d=>conj(le(1,d),lt(d,p),dvd(d,p))
const whole=d=>conj(le(1,d),le(d,p),dvd(d,p))
const equalities=d=>either(eq(d,1),eq(d,p))
const p1=pack(refl(1),bound(p),use('one_divides',p))
const f1=pack(refl(1),weaken(1,p,bound(p)),use('one_divides',p))
const fP=pack(weaken(1,p,bound(p)),refl(p),selfDvd(p))
lemma('scope_prime_proper_divisor_membership',[p,d],[Pr(p)],iff(proper(d),eq(d,1)),both(
  intro(unpack([le(1,d),lt(d,p),dvd(d,p)],'hyp',['dne',intro(mp(eq(d,p),ne(d,p),nonunitDvd(p,d,'hyp','hyp','hyp')))])),
  intro(change(proper,1,d,sym(),p1))))
lemma('scope_prime_full_divisor_membership',[p,d],[Pr(p)],iff(whole(d),equalities(d)),both(
  intro(unpack([le(1,d),le(d,p),dvd(d,p)],'hyp',intro(nonunitDvd(p,d,'hyp','hyp','hyp')))),
  intro(cases(whole(d),eq(d,1),change(whole,1,d,sym(),f1),
    change(whole,p,d,sym(mp(neg(eq(d,1)),'hyp','hyp')),fP)))))
const ids=['nat_prime_one_lt','scope_prime_proper_divisor_membership','scope_prime_full_divisor_membership']
lemma('scope_divisor_range_fold_bundle',[],[],ids.map(n=>entries.get(n).formula).reduceRight((b,a)=>and(a,b)),pack(...ids.map(n=>use(n))))
const req=request('scope_divisor_range_fold_bundle');fs.mkdirSync('.work/divisor-fold-build',{recursive:true});fs.writeFileSync('.work/divisor-fold-build/plan.json',JSON.stringify(req));console.log('proof bytes',JSON.stringify(req).length)

