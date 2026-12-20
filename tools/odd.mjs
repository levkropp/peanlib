import {vars,add,mul,eq,neg,imp,all,gen,intro,mp,both,obtain,witness,via,sym,lemma,apply,use,
  congr} from './calculus.mjs'
import {ne,change} from './order.mjs'
import {coprime as C,quotient as Q,even as E,odd as O} from './graphs.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {iff,forward,reverse} from './divisibility.mjs'
import {readQ,readR,identity} from './mod-order.mjs'
import {inc} from './log-division.mjs'
import {commonOne,dividesThrough,selfDvd} from './euclid.mjs'
import {flipC} from './coprime.mjs'
import {remIs,readRem,oneMod} from './parity.mjs'
import {evenDvd,dvdEven,isOdd,oddNotEven} from './even.mjs'

const [a,b,q,r,t]=vars('a b half remainder term')
const twice=q=>mul(2,q),value=q=>inc(twice(q))
const residue=(a,q,r,p)=>via(add(twice(q),r),
  congr(t,add(twice(q),t),1,r,sym(readRem(a,2,1,r,isOdd(a,p)))),identity(a,2,q,r))
const witnessOdd=readQ(a,2,q,readR(a,2,r,witness(q,sym(residue(a,q,r)))))
const excludeEven=obtain(q,eq(a,value(q)),'hyp',
  change(t=>neg(E(t)),value(q),a,sym(),use('nat_not_even_bit1',q)))
lemma('nat_not_even_iff_odd',[a],[],iff(neg(E(a)),O(a)),both(intro(witnessOdd),intro(excludeEven)))
export const odd=(a,p)=>forward(neg(E(a)),O(a),use('nat_not_even_iff_odd',a),p)
export const noEven=(a,p)=>reverse(neg(E(a)),O(a),use('nat_not_even_iff_odd',a),p)
export const noOdd=(a,p='hyp')=>intro(mp(E(a),noEven(a),p))
lemma('nat_not_odd_iff_even',[a],[],iff(neg(O(a)),E(a)),
  both(intro(['dne',intro(mp(O(a),'hyp',odd(a)))]),intro(noOdd(a))))
export const fromNoOdd=(a,p)=>forward(neg(O(a)),E(a),use('nat_not_odd_iff_even',a),p)
lemma('nat_even_or_odd',[a],[],either(E(a),O(a)),intro(odd(a)))
lemma('nat_not_odd_zero',[],[],neg(O(0)),noOdd(0,witness(0)))
lemma('nat_odd_iff',[a],[],iff(O(a),oneMod(a)),
  both(intro(isOdd(a,noEven(a))),intro(odd(a,oddNotEven(a)))))
const evenIff=use('nat_even_iff',a),half=remIs(a,2,0)
lemma('nat_not_odd_iff',[a],[],iff(neg(O(a)),half),
  both(intro(forward(E(a),half,evenIff,fromNoOdd(a))),intro(noOdd(a,reverse(E(a),half,evenIff)))))
lemma('odd_not_two_dvd_nat',[a],[O(a)],neg(dvd(2,a)),intro(mp(E(a),noEven(a),dvdEven(a))))
lemma('odd_of_dvd_nat',[a,b],[O(b),dvd(a,b)],O(a),
  odd(a,intro(mp(dvd(2,b),apply('odd_not_two_dvd_nat',[b]),
    dividesThrough(2,a,b,evenDvd(a))))))
lemma('odd_ne_two_of_dvd_nat',[a,b],[O(b),dvd(a,b)],neg(eq(a,2)),
  intro(mp(dvd(2,b),apply('odd_not_two_dvd_nat',[b]),change(t=>dvd(t,b),a,2,'hyp','hyp'))))

const baseEquation=readR(a,2,r,residue(a,q,r,noEven(a)))
for(const [name,lhs] of [
  ['nat_two_mul_div_two_add_one_of_odd',value(q)],
  ['nat_div_two_mul_two_add_one_of_odd',inc(mul(q,2))],
  ['nat_one_add_div_two_mul_two_of_odd',add(1,mul(q,2))]
]){
  lemma(name,[a],[O(a)],all(q,imp(Q(a,2,q),eq(lhs,a))),
    gen(q,intro(via(value(q),'ring',baseEquation))))
}
const notTwo=odd(a,intro(mp(eq(1,2),ne(1,2,witness(0)),
  sym(commonOne(2,a,2,selfDvd(2),evenDvd(a))))))
const ac=inc(mul(q,2))
const coprime=obtain(q,eq(a,value(q)),'hyp',change(t=>C(2,t),ac,a,via(value(q),'ring',sym()),
  flipC(ac,2,use('coprime_one_add_multiple',q,2))))
lemma('nat_coprime_two_left',[a],[],iff(C(2,a),O(a)),both(intro(notTwo),intro(coprime)))
lemma('nat_coprime_two_right',[a],[],iff(C(a,2),O(a)),
  both(intro(forward(C(2,a),O(a),use('nat_coprime_two_left',a),flipC(a,2))),
    intro(flipC(2,a,reverse(C(2,a),O(a),use('nat_coprime_two_left',a))))))
