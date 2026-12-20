import {vars,mul,eq,lt,le,neg,impl,conj,every,gen,gens,intro,intros,mp,both,unpack,obtain,
  witness,sym,rw,lemma,apply,use,invoke,cases} from './calculus.mjs'
import {refl,strict,eqLE,change,notLt} from './order.mjs'
import {coprime as C,even as E,odd as O,sub,totient as T} from './graphs.mjs'
import {divides as dvd,either,prime as Pr} from './sequence.mjs'
import {pos,iff,byEq,forward,reverse} from './divisibility.mjs'
import {readSub} from './log-division.mjs'
import {commonOne,dividesThrough,selfDvd} from './euclid.mjs'
import {evenDvd,dvdEven} from './even.mjs'
import {noEven,fromNoOdd} from './odd.mjs'
import {nonunit,reverseNe} from './prime.mjs'
import {withTotient,sameTotient} from './counting.mjs'
import {totAt,atTot,setInput,oneLeft,oneRight,t0,t2,tPos} from './totient.mjs'
import {timesT} from './totient-period.mjs'
import {predPrime,phiPrime} from './totient-prime.mjs'
import {adjustT,dvdT} from './totient-product.mjs'

const [n,x,p,a,b,y,r,u,w]=vars('number value factor a b second pred firstResult secondResult')

// Either 4 divides n or an odd prime divides n. In the latter case,
// the totient of that prime is an even divisor of the totient of n.
const four=adjustT(mul(2,2),mul(2,1),4,2,timesT(2,2,1,selfDvd(2),t2))
const small=dvdEven(x,dvdT(4,n,2,x,'hyp',four))
const ps=[Pr(p),dvd(p,n),O(p)]
const predEven=invoke([u],[sub(p,1,u)],E(u),[r],[],
  apply('nat_prime_even_sub_one',[p],['hyp',apply('odd_ne_two_of_dvd_nat',[p,p],['hyp',selfDvd(p)])]))
const larger=readSub(p,1,r,dvdEven(x,dividesThrough(2,r,x,evenDvd(r,predEven),
  dvdT(p,n,r,x,'hyp',phiPrime(p,r,'hyp',predPrime(p,r))))))
const split=mp(neg(dvd(4,n)),apply('nat_four_dvd_or_exists_odd_prime_and_dvd_of_two_lt',[n]))
lemma('nat_totient_even',[n],[lt(2,n)],totAt(n,E),
  gen(x,intro(cases(E(x),dvd(4,n),small,obtain(p,conj(...ps),split,unpack(ps,'hyp',larger))))))

export const unitInputs=m=>either(eq(m,1),eq(m,2))
export const unitT=m=>totAt(m,t=>eq(t,1))
export const oddT=m=>totAt(m,O)
const atSmall=(m,t,h='hyp')=>cases(eq(t,1),eq(m,1),
  apply('nat_totient_one',[t],[setInput(m,1,t,'hyp')]),
  apply('nat_totient_two',[t],[setInput(m,2,t,mp(neg(eq(m,1)),h))]))
lemma('totient_eq_one_of_small',[n,x],[unitInputs(n),T(n,x)],eq(x,1),atSmall(n,x))
const smallCount=(m,x,h,p)=>apply('totient_eq_one_of_small',[m,x],[h,p])
const ifZero=intro(mp(O(0),use('nat_not_odd_zero'),atTot(n,O,0,setInput(0,n,0,sym(),t0))))
const lower=strict(1,n,pos(n,ifZero),reverseNe(n,1))
const upper=notLt(2,n,intro(withTotient(n,x,mp(E(x),noEven(x,atTot(n,O,x)),
  atTot(n,E,x,'hyp',apply('nat_totient_even',[n]))))))
lemma('nat_odd_totient_iff',[n],[],iff(oddT(n),unitInputs(n)),both(
  intros(2,eqLE(n,2,upper,lower)),
  intro(gen(x,intro(change(O,1,x,sym(smallCount(n,x)),witness(0)))))))
export const smallOfOdd=(m,h)=>forward(oddT(m),unitInputs(m),use('nat_odd_totient_iff',m),h)
const oddOfUnit=m=>gen(x,intro(change(O,1,x,sym(atTot(m,t=>eq(t,1),x)),witness(0))))
lemma('nat_totient_eq_one_iff',[n],[],iff(unitT(n),unitInputs(n)),both(
  intro(smallOfOdd(n,oddOfUnit(n))),intro(gen(x,intro(smallCount(n,x))))))
export const smallOfUnit=(m,h)=>forward(unitT(m),unitInputs(m),use('nat_totient_eq_one_iff',m),h)
export const unitOfSmall=(m,h)=>reverse(unitT(m),unitInputs(m),use('nat_totient_eq_one_iff',m),h)
const positiveUnit=gen(x,intro(eqLE(x,1,atTot(n,t=>le(t,1),x),tPos(n,x))))
lemma('nat_dvd_two_of_totient_le_one',[n],[lt(0,n),totAt(n,t=>le(t,1))],dvd(n,2),
  cases(dvd(n,2),eq(n,1),witness(2,rw(n,1,'hyp')),byEq(n,2,mp(neg(eq(n,1)),smallOfUnit(n,positiveUnit)))))
lemma('nat_odd_totient_iff_eq_one',[n],[],iff(oddT(n),unitT(n)),
  both(intro(unitOfSmall(n,smallOfOdd(n))),intro(oddOfUnit(n))))

// Two even counts share the divisor 2. Conversely the count of
// either exceptional input is 1, which is coprime to every number.
const bothC=every([x,y],impl(T(a,x),T(b,y),C(x,y)))
const choices=either(unitInputs(a),unitInputs(b))
const twoDvd=(m,t)=>evenDvd(t,fromNoOdd(t,intro(mp(unitInputs(m),'hyp',
  smallOfOdd(m,gen(u,intro(change(O,t,u,sameTotient(m,t,u),'hyp'))))))))
const atPair=invoke([u,w],[T(a,u),T(b,w)],C(u,w),[x,y])
const impossible=withTotient(a,x,withTotient(b,y,mp(eq(2,1),nonunit(2,refl(2)),
  commonOne(x,y,2,twoDvd(a,x),twoDvd(b,y),atPair))))
const coprime=cases(C(x,y),unitInputs(a),
  change(t=>C(t,y),1,x,sym(smallCount(a,x)),oneLeft(y)),
  change(t=>C(x,t),1,y,sym(smallCount(b,y,mp(neg(unitInputs(a)),'hyp'))),oneRight(x)))
lemma('nat_totient_coprime_totient_iff',[a,b],[],iff(bothC,choices),both(
  intros(2,['dne',intro(impossible)]),intro(gens([x,y],intros(2,coprime)))))
