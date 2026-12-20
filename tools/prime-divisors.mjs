import {vars,v,s,mul,eq,lt,neg,imp,impl,and,conj,all,ex,gen,intro,intros,mp,pack,both,unpack,
  obtain,witness,sym,lemma,apply,use,have,spec,invoke,induct,absurd,cases} from './calculus.mjs'
import {refl,zero,conflict,ltLe,change,unsucc} from './order.mjs'
import {coprime as C,lcm as L} from './graphs.mjs'
import {divides as dvd,either,prime as Pr} from './sequence.mjs'
import {iff,factor,reverse} from './divisibility.mjs'
import {commonOne,dividesThrough,selfDvd,dvdZero} from './euclid.mjs'
import {factorLeft,factorRight} from './scaling.mjs'
import {nonunit,primeNu,primeSplit} from './prime.mjs'
import {withDivisor,atLeastTwo} from './prime-factors.mjs'
import {la,lb,outL,useL} from './lcm.mjs'

// A proof of P at x can use P at any strictly smaller argument. The
// resulting script uses only the ordinary induction rule on a bound.
// The callback receives the fresh x and a builder ih(y, proofOfLt).
export function strongInduction(P,step){
  const [k,x,y,z]=vars('limit current earlier argument')
  const below=(x,k)=>all(x,imp(lt(x,k),P(x)))
  const ih=(t,h)=>mp(lt(t,x),spec(y,imp(lt(y,x),P(y)),t),h)
  const smaller=gen(y,intro(mp(lt(y,k),spec(z,imp(lt(z,k),P(z)),y),
    ltLe(y,x,k,'hyp',unsucc(x,k)))))
  const begin=gen(x,intro(absurd(conflict(x,0,'hyp',zero(x)))))
  const next=gen(x,intro(have(below(y,x),smaller,step(x,ih))))
  return have(all(k,below(x,k)),induct(k,begin,next),
    gen(x,mp(lt(x,s(x)),spec(y,imp(lt(y,s(x)),P(y)),x,spec(k,below(z,k),s(x))),refl(s(x)))))
}

// Every number other than one has a prime divisor, including zero.
// The composite branch recurses on a proper divisor and closes by
// transitivity, with no factorization procedure in the checker.
const [n,p,q,a,b,d,c,l]=vars('n prime q a b d c multiple')
const pf=(n,p)=>and(Pr(p),dvd(p,n))
export const somePrime=n=>{
  const p=v('factor')
  return ex(p,pf(n,p))
}
export const withPrime=(n,p,body,h)=>obtain(p,pf(n,p),mp(neg(eq(n,1)),use('nat_exists_prime_and_dvd',n),h),
  unpack([Pr(p),dvd(p,n)],'hyp',body))
const factorProperty=n=>imp(neg(eq(n,1)),somePrime(n))
const step=(x,ih)=>{
  const zeroCase=witness(2,both(use('nat_prime_two'),change(t=>dvd(2,t),0,x,sym(),dvdZero(2))))
  const recurse=mp(neg(eq(d,1)),ih(d,'hyp'),nonunit(d))
  const lift=obtain(p,pf(d,p),recurse,unpack([Pr(p),dvd(p,d)],'hyp',
    witness(p,both('hyp',dividesThrough(p,d,x)))))
  return intro(cases(somePrime(x),eq(x,0),zeroCase,cases(somePrime(x),Pr(x),
    witness(x,both('hyp',selfDvd(x))),withDivisor(x,d,lift,atLeastTwo(x)))))
}
lemma('nat_exists_prime_and_dvd',[],[],all(n,factorProperty(n)),strongInduction(factorProperty,step))
const noBad=all(p,imp(Pr(p),neg(dvd(p,n))))
const noFactor=gen(p,intros(2,mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),
  change(t=>dvd(p,t),n,1,'hyp','hyp'))))
const badFactor=invoke([q],[Pr(q),dvd(q,n)],'bot',[p])
lemma('nat_eq_one_iff_not_exists_prime_dvd',[n],[],iff(eq(n,1),noBad),
  both(intro(noFactor),intro(['dne',intro(withPrime(n,p,badFactor))])))
lemma('nat_ne_one_iff_exists_prime_dvd',[n],[],iff(neg(eq(n,1)),somePrime(n)),
  both(intro(mp(neg(eq(n,1)),use('nat_exists_prime_and_dvd',n))),
    intros(2,have(noBad,noFactor,obtain(p,pf(n,p),'hyp',unpack([Pr(p),dvd(p,n)],'hyp',badFactor))))))

const excluding=end=>all(p,impl(Pr(p),dvd(p,a),dvd(p,b),end))
const noCommon=all(p,impl(Pr(p),dvd(p,a),neg(dvd(p,b))))
const intoBoth=[dividesThrough(p,d,a),dividesThrough(p,d,b)]
const incompatible=invoke([q],[Pr(q),dvd(q,a),dvd(q,b)],'bot',[p],['hyp',...intoBoth])
lemma('coprime_of_no_common_prime',[a,b],[noCommon],C(a,b),
  gen(d,intros(2,['dne',intro(withPrime(d,p,incompatible))])))
lemma('nat_coprime_of_dvd_prime',[a,b],[excluding(dvd(p,1))],C(a,b),
  apply('coprime_of_no_common_prime',[a,b],[gen(p,intros(3,mp(dvd(p,1),
    apply('nat_prime_not_dvd_one',[p]),invoke([q],[Pr(q),dvd(q,a),dvd(q,b)],dvd(q,1),[p]))))]))
const common=[Pr(p),dvd(p,a),dvd(p,b)],shared=ex(q,conj(Pr(q),dvd(q,a),dvd(q,b)))
lemma('nat_prime_not_coprime_iff_dvd',[a,b],[],iff(neg(C(a,b)),shared),
  both(intro(['dne',intro(mp(C(a,b),'hyp',apply('coprime_of_no_common_prime',[a,b],
    [gen(p,intros(3,mp(shared,'hyp',witness(p,pack('hyp','hyp','hyp')))))])))]),
    intro(obtain(p,conj(...common),'hyp',unpack(common,'hyp',intro(
      mp(eq(p,1),primeNu(p),commonOne(a,b,p))))))))
const stronger=all(p,impl(Pr(p),dvd(p,a),dvd(mul(p,a),b)))
const loaded=invoke([q],[Pr(q),dvd(q,a)],dvd(mul(q,a),b),[p])
lemma('nat_dvd_of_forall_prime_mul_dvd',[a,b],[stronger],dvd(a,b),
  cases(dvd(a,b),eq(a,1),change(t=>dvd(t,b),1,a,sym(),use('one_divides',b)),
    withPrime(a,p,dividesThrough(a,mul(p,a),b,factorRight(p,a),loaded))))

// LCM is the least common multiple graph, proved total independently.
const inL=all(l,imp(L(a,b,l),dvd(p,l)))
const alternative=either(dvd(p,a),dvd(p,b))
const inProduct=useL(a,b,l,dividesThrough(p,l,mul(a,b),
  invoke([d],[L(a,b,d)],dvd(p,d),[l]),outL(a,b,l,mul(a,b),factorLeft(a,b),factorRight(a,b))))
lemma('nat_prime_dvd_or_dvd_of_dvd_lcm',[p,a,b],[Pr(p),inL],alternative,
  intro(primeSplit(p,a,b,'hyp',inProduct)))
lemma('nat_prime_dvd_lcm',[p,a,b],[Pr(p)],iff(inL,alternative),
  both(intro(apply('nat_prime_dvd_or_dvd_of_dvd_lcm',[p,a,b])),
    intro(gen(l,intro(cases(dvd(p,l),dvd(p,a),dividesThrough(p,a,l,'hyp',la(a,b,l)),
      dividesThrough(p,b,l,mp(neg(dvd(p,a)),'hyp'),lb(a,b,l))))))))
lemma('nat_prime_not_dvd_lcm',[p,a,b],[Pr(p),neg(dvd(p,a)),neg(dvd(p,b))],neg(inL),
  intro(mp(dvd(p,b),'hyp',mp(neg(dvd(p,a)),apply('nat_prime_dvd_or_dvd_of_dvd_lcm',[p,a,b])))))
const distinct=reverse(C(a,b),neg(eq(a,b)),apply('nat_coprime_primes',[a,b]))
lemma('nat_prime_dvd_mul_of_dvd_ne',[a,b,c],[neg(eq(a,b)),Pr(a),Pr(b),dvd(a,c),dvd(b,c)],dvd(mul(a,b),c),
  outL(a,b,mul(a,b),c,'hyp','hyp',apply('lcm_of_coprime',[a,b],[distinct])))
