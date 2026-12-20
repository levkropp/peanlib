import {vars,s,add,mul,eq,lt,le,neg,imp,conj,all,ex,gen,intro,mp,pack,both,witness,via,sym,
  rw,lemma,apply,use,have,cases,congr} from './calculus.mjs'
import {refl,trans,times,strict,ne,leLt,weaken,change,notLt} from './order.mjs'
import {even as E,odd as O,sub,pred} from './graphs.mjs'
import {divides as dvd,either,prime as Pr} from './sequence.mjs'
import {pos,iff,factor} from './divisibility.mjs'
import {subEq} from './truncated.mjs'
import {dividesThrough,selfDvd} from './euclid.mjs'
import {oneMod} from './parity.mjs'
import {evenDvd,isOdd,oddNotEven} from './even.mjs'
import {noEven,odd} from './odd.mjs'
import {bound,nonunitDvd,nonunit,reverseNe,primeNu} from './prime.mjs'
import {withPrime} from './prime-divisors.mjs'

const [p,n,k,x,a,b,c,d]=vars('p n half predecessor a b c prime')
const two=use('nat_prime_two')
const ifEven=sym(nonunitDvd(p,2,'hyp',evenDvd(p),primeNu(2,two)))
lemma('nat_prime_even_iff',[p],[Pr(p)],iff(E(p),eq(p,2)),
  both(intro(ifEven),intro(change(E,2,p,sym(),witness(1)))))
const exceptTwo=neg(eq(p,2))
const oddPrime=odd(p,intro(mp(eq(p,2),'hyp',ifEven)))
lemma('nat_prime_odd_of_ne_two',[p],[Pr(p),exceptTwo],O(p),oddPrime)
lemma('nat_prime_eq_two_or_odd_prime',[p],[Pr(p)],either(eq(p,2),O(p)),intro(oddPrime))
lemma('nat_prime_eq_two_or_odd',[p],[Pr(p)],either(eq(p,2),oneMod(p)),intro(isOdd(p,noEven(p,oddPrime))))
const ifOdd=apply('odd_ne_two_of_dvd_nat',[p,p],['hyp',selfDvd(p)])
const three=strict(2,p,bound(p),reverseNe(p,2,ifOdd))
lemma('nat_prime_odd_iff',[p],[Pr(p)],iff(O(p),le(3,p)),
  both(intro(three),intro(apply('nat_prime_odd_of_ne_two',[p],['hyp',reverseNe(2,p,ne(2,p))]))))
lemma('nat_prime_mod_two_eq_one_iff_ne_two',[p],[Pr(p)],iff(oneMod(p),exceptTwo),
  both(intro(have(O(p),odd(p,oddNotEven(p)),ifOdd)),intro(isOdd(p,noEven(p,oddPrime)))))
const fourComposite=change(t=>neg(Pr(t)),mul(2,2),4,'ring',apply('nat_not_prime_mul',[2,2],
  [primeNu(2,two),primeNu(2,two)]))
const noFour=intro(mp(Pr(4),fourComposite,change(Pr,p,4,sym(),'hyp')))
lemma('nat_prime_five_le_of_ne_two_of_ne_three',[p],[Pr(p),exceptTwo,neg(eq(p,3))],le(5,p),
  strict(4,p,strict(3,p,have(O(p),oddPrime,three),reverseNe(p,3)),noFour))

const plusOne=subEq(p,1,x,weaken(1,p,bound(p)))
lemma('nat_prime_pred_pos',[p],[Pr(p)],all(x,imp(pred(p,x),lt(0,x))),
  gen(x,intro(pos(x,intro(mp(eq(p,1),primeNu(p),via(add(1,x),sym(plusOne),rw(x,0,'hyp'))))))))
lemma('nat_succ_pred_prime',[p],[Pr(p)],all(x,imp(pred(p,x),eq(s(x),p))),
  gen(x,intro(via(add(1,x),'ring',plusOne))))
lemma('nat_prime_even_sub_one',[p],[Pr(p),exceptTwo],all(x,imp(sub(p,1,x),E(x))),
  apply('nat_odd_sub_odd',[p,1],[oddPrime,witness(0)]))

// Removing a single factor of two leaves a nonunit when n > 2.
// If four does not divide n, its remaining factor cannot be even.
const oddFactor=ex(p,conj(Pr(p),dvd(p,n),O(p)))
const nPositive=nonunit(n,leLt(1,2,n,use('le_succ',1)))
const oddCase=withPrime(n,p,witness(p,pack('hyp','hyp',
  apply('odd_of_dvd_nat',[p,n],[odd(n,intro(mp(dvd(2,n),'hyp',evenDvd(n))))]))),nPositive)
const kUnit=intro(mp(eq(2,n),ne(2,n),via(mul(2,k),sym(rw(k,1,'hyp')),'hyp')))
const pDivides=dividesThrough(p,k,n,'hyp',witness(2,via(mul(2,k),'ring','hyp')))
const noTwo=intro(mp(dvd(4,n),'hyp',factor(p,k,x,
  witness(x,via(mul(2,mul(p,x)),sym(rw(p,2,'hyp')),mul(2,k),congr(d,mul(2,d),mul(p,x),k),'hyp')))))
const afterTwo=factor(2,n,k,withPrime(k,p,witness(p,pack('hyp',pDivides,
  apply('nat_prime_odd_of_ne_two',[p],['hyp',noTwo]))),kUnit))
lemma('nat_four_dvd_or_exists_odd_prime_and_dvd_of_two_lt',[n],[lt(2,n)],either(dvd(4,n),oddFactor),
  intro(cases(oddFactor,dvd(2,n),afterTwo,oddCase)))

// This is the conditional interval step. It does not establish the
// initial interval or the eventual prime bound.
const interval=ex(d,conj(Pr(d),lt(a,d),le(d,mul(2,a))))
lemma('nat_exists_prime_lt_and_le_two_mul_succ',[a,b,c],
  [Pr(c),le(c,mul(2,b)),imp(lt(a,b),interval),lt(a,c)],interval,
  cases(interval,lt(a,b),mp(lt(a,b),'hyp'),witness(c,pack('hyp','hyp',
    trans(c,mul(2,b),mul(2,a),'hyp',times(2,2,b,a,refl(2),notLt(a,b)))))))
