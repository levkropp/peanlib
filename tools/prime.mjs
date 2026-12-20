import {vars,v,mul,eq,lt,le,neg,imp,and,all,gen,intro,intros,mp,both,left,right,sym,lemma,
  apply,use,invoke,cases} from './calculus.mjs'
import {zero,conflict,strict,ne,weaken,change} from './order.mjs'
import {coprime as C} from './graphs.mjs'
import {divides as dvd,either,prime as Pr} from './sequence.mjs'
import {iff,byEq,forward,dvdLE} from './divisibility.mjs'
import {commonOne,selfDvd} from './euclid.mjs'
import {mulDivides,dividesMul} from './scaling.mjs'

// Primality here is a PA predicate on a number and all its divisors.
// Disjunction is encoded by the existing implication from a negation.
const [p,d,q,b,c]=vars('p divisor q b c')
const rule=(a,b)=>either(eq(b,1),eq(b,a))
const divisors=a=>{
  const i=v('candidate')
  return all(i,imp(dvd(i,a),rule(a,i)))
}
export const bound=(a,h)=>left(divisors(a),h)
const whole=(a,b,h,e)=>{
  const i=v('candidate')
  return invoke([i],[dvd(i,a)],rule(a,i),[b],[e],right(lt(1,a),h))
}
export const nonunitDvd=(a,b,h,e,u)=>mp(neg(eq(b,1)),whole(a,b,h,e),u)
export const reverseNe=(a,b,h='hyp')=>intro(mp(eq(a,b),h,sym()))
export const nonunit=(a,h)=>reverseNe(1,a,ne(1,a,h))
export const nonzero=(a,h)=>reverseNe(0,a,ne(0,a,h))
export const primeNz=(a,h)=>nonzero(a,weaken(1,a,bound(a,h)))
export const primeNu=(a,h)=>nonunit(a,bound(a,h))
lemma('nat_not_prime_zero',[],[],neg(Pr(0)),intro(conflict(1,0,bound(0),zero(1))))
lemma('nat_prime_zero_false',[],[Pr(0)],'bot',mp(Pr(0),use('nat_not_prime_zero')))
lemma('nat_not_prime_one',[],[],neg(Pr(1)),intro(mp(lt(1,1),use('lt_irrefl',1),bound(1))))
lemma('nat_prime_one_false',[],[Pr(1)],'bot',mp(Pr(1),use('nat_not_prime_one')))
lemma('nat_prime_ne_zero',[p],[Pr(p)],neg(eq(p,0)),primeNz(p))
lemma('nat_prime_pos',[p],[Pr(p)],lt(0,p),weaken(1,p,bound(p)))
lemma('nat_prime_two_le',[p],[Pr(p)],le(2,p),bound(p))
lemma('nat_prime_one_lt',[p],[Pr(p)],lt(1,p),bound(p))
lemma('nat_prime_one_le',[p],[Pr(p)],le(1,p),weaken(1,p,bound(p)))
lemma('nat_prime_ne_one',[p],[Pr(p)],neg(eq(p,1)),primeNu(p))
lemma('nat_prime_eq_one_or_self_of_dvd',[p],[Pr(p)],divisors(p),right(lt(1,p)))
lemma('nat_prime_def',[p],[],iff(Pr(p),and(le(2,p),divisors(p))),
  both(intro('hyp'),intro('hyp')))
lemma('nat_dvd_prime',[p,b],[Pr(p)],iff(dvd(b,p),rule(p,b)),
  both(intro(whole(p,b)),intro(cases(dvd(b,p),eq(b,1),
    change(t=>dvd(t,p),1,b,sym(),use('one_divides',p)),byEq(b,p,mp(neg(eq(b,1)),'hyp'))))))
lemma('nat_dvd_prime_two_le',[p,b],[Pr(p),le(2,b)],iff(dvd(b,p),eq(b,p)),
  both(intro(nonunitDvd(p,b,'hyp','hyp',nonunit(b))),intro(byEq(b,p))))
lemma('nat_prime_dvd_iff_eq',[p,b],[Pr(p),neg(eq(b,1))],iff(dvd(b,p),eq(p,b)),
  both(intro(sym(nonunitDvd(p,b))),intro(byEq(b,p,sym()))))
lemma('nat_prime_dvd_prime_iff_eq',[p,q],[Pr(p),Pr(q)],iff(dvd(p,q),eq(p,q)),
  both(intro(nonunitDvd(q,p,'hyp','hyp',primeNu(p))),intro(byEq(p,q))))
lemma('nat_prime_not_dvd_one',[p],[Pr(p)],neg(dvd(p,1)),
  intro(mp(eq(p,1),primeNu(p),apply('dvd_one',[p]))))

// If a nonunit divides p and b, then p divides b. This proof of
// Euclid's lemma uses coprime cancellation proved earlier in PA.
export const primeC=(p,b,h,e='hyp')=>gen(d,intros(2,['dne',intro(
  mp(dvd(p,b),e,change(t=>dvd(t,b),d,p,nonunitDvd(p,d,h),'hyp')))]))
export const primeNotDvd=(p,b,h,e)=>intro(mp(eq(p,1),primeNu(p,h),
  commonOne(p,b,p,selfDvd(p),'hyp',e)))
lemma('nat_prime_coprime_iff_not_dvd',[p,b],[Pr(p)],iff(C(p,b),neg(dvd(p,b))),
  both(intro(primeNotDvd(p,b)),intro(primeC(p,b))))
lemma('nat_prime_dvd_iff_not_coprime',[p,b],[Pr(p)],iff(dvd(p,b),neg(C(p,b))),
  both(intros(2,mp(dvd(p,b),primeNotDvd(p,b))),intro(['dne',intro(mp(C(p,b),'hyp',primeC(p,b)))])))
export const primeSplit=(p,b,c,h,e)=>forward(dvd(p,mul(b,c)),dvd(p,c),
  apply('nat_coprime_dvd_mul_left',[b,c,p],[primeC(p,b,h)]),e)
lemma('nat_prime_dvd_mul',[p,b,c],[Pr(p)],iff(dvd(p,mul(b,c)),either(dvd(p,b),dvd(p,c))),
  both(intros(2,primeSplit(p,b,c)),intro(cases(dvd(p,mul(b,c)),dvd(p,b),
    mulDivides(p,b,c),dividesMul(p,b,c,mp(neg(dvd(p,b)),'hyp'))))))
lemma('nat_prime_not_dvd_mul',[p,b,c],[Pr(p),neg(dvd(p,b)),neg(dvd(p,c))],neg(dvd(p,mul(b,c))),
  intro(mp(dvd(p,c),'hyp',primeSplit(p,b,c))))
lemma('nat_coprime_primes',[p,q],[Pr(p),Pr(q)],iff(C(p,q),neg(eq(p,q))),
  both(intros(2,mp(dvd(p,q),primeNotDvd(p,q),byEq(p,q))),
    intro(primeC(p,q,'hyp',intro(mp(eq(p,q),'hyp',nonunitDvd(q,p,'hyp','hyp',primeNu(p))))))))
lemma('nat_coprime_or_dvd_of_prime',[p],[Pr(p)],all(b,either(C(p,b),dvd(p,b))),
  gen(b,intro(['dne',intro(mp(C(p,b),'hyp',primeC(p,b)))])))
lemma('nat_coprime_of_lt_prime',[b,p],[neg(eq(b,0)),lt(b,p),Pr(p)],C(p,b),
  primeC(p,b,'hyp',intro(conflict(b,p,'hyp',dvdLE(p,b)))))
lemma('nat_eq_or_coprime_of_le_prime',[b,p],[neg(eq(b,0)),le(b,p),Pr(p)],either(eq(p,b),C(p,b)),
  intro(apply('nat_coprime_of_lt_prime',[b,p],['hyp',strict(b,p,'hyp',reverseNe(p,b))])))
