import {vars,v,add,mul,eq,le,neg,imp,impl,and,all,every,gen,gens,intro,intros,mp,both,left,
  right,witness,via,sym,lemma,apply,use,have,invoke,cases,congr} from './calculus.mjs'
import {opposite,change} from './order.mjs'
import {remainder as R,even as E,odd as O,sub} from './graphs.mjs'
import {either} from './sequence.mjs'
import {iff,forward,reverse,contradict} from './divisibility.mjs'
import {readR,sameRemainder,residuesEqual} from './mod-order.mjs'
import {subZero} from './truncated.mjs'
import {readSub,inc} from './log-division.mjs'
import {factorLeft,factorRight} from './scaling.mjs'
import {toMod} from './parity.mjs'
import {evenDvd,isOdd,toParity,sameParity,evenSum,sumEven} from './even.mjs'
import {noEven,noOdd,fromNoOdd,odd} from './odd.mjs'
const [a,b,x,y,z,t]=vars('a b residue value other term')

const alike=(a,b)=>iff(O(a),O(b)),cross=(a,b)=>iff(O(a),E(b))
const oddStep=(a,b,p)=>intro(odd(b,intro(mp(E(a),noEven(a),reverse(E(a),E(b),p)))))
const parity=(a,b,p)=>both(oddStep(a,b,p),
  intro(odd(a,intro(mp(E(b),noEven(b),forward(E(a),E(b),p))))))
const evenBoth=(a,b,p)=>both(
  intro(fromNoOdd(b,intro(mp(O(a),noOdd(a),reverse(O(a),O(b),p))))),
  intro(fromNoOdd(a,intro(mp(O(b),noOdd(b),forward(O(a),O(b),p))))))
const modOdd=all(x,imp(R(a,b,x),O(x)))
const agree=parity(x,a,toParity(x,a,apply('nat_mod_eq_of_dvd',[2,b,x,a],
  [evenDvd(b),sameRemainder(a,b,x)])))
lemma('odd_mod_even',[a,b],[O(a),E(b)],modOdd,gen(x,intro(reverse(O(x),O(a),agree))))
lemma('odd_mod_even_iff',[a,b],[E(b)],iff(modOdd,O(a)),both(
  intro(readR(a,b,x,forward(O(x),O(a),agree,invoke([z],[R(a,b,z)],O(z),[x])))),
  intro(apply('odd_mod_even',[a,b]))))

const step=use('nat_even_add_one',a)
const evenFromNext=['dne',intro(mp(E(inc(a)),noEven(inc(a)),reverse(E(inc(a)),neg(E(a)),step)))]
lemma('nat_odd_add_one',[a],[],iff(O(inc(a)),neg(O(a))),
  both(intro(noOdd(a,evenFromNext)),intro(odd(inc(a),intro(mp(E(a),
    forward(E(inc(a)),neg(E(a)),step),fromNoOdd(a)))))))

const sum=add(a,b),same=sameParity(a,b)
const m=apply('nat_mod_eq_add_left',[2,b,1,a],[toMod(b,2,1,isOdd(b,noEven(b)))])
const replace=congr(t,add(x,t),y,z,residuesEqual(2,sum,inc(a),y,z,m))
lemma('nat_mod_two_add_add_odd_mod_two',[a,b],[O(b)],
  every([x,y],impl(R(a,2,x),R(sum,2,y),eq(add(x,y),1))),
  gens([x,y],intros(2,readR(inc(a),2,z,via(add(x,z),replace,
    apply('nat_mod_two_add_succ_mod_two',[a,x,z]))))))

lemma('nat_even_add_prime',[a,b],[],iff(E(sum),alike(a,b)),
  both(intro(parity(a,b,evenSum(a,b))),intro(sumEven(a,b,evenBoth(a,b)))))
const cut=p=>{const k=v('difference');return all(k,imp(sub(a,b,k),p(k)))}
const old=apply('nat_even_sub',[a,b])
lemma('nat_even_sub_prime',[a,b],[le(b,a)],iff(cut(E),alike(a,b)),
  both(intro(parity(a,b,forward(cut(E),same,old))),
    intro(reverse(cut(E),same,old,evenBoth(a,b)))))
const subEven=invoke([z],[sub(a,b,z)],E(z),[x],[],
  reverse(cut(E),alike(a,b),apply('nat_even_sub_prime',[a,b]),both(intro('hyp'),intro('hyp'))))
lemma('nat_odd_sub_odd',[a,b],[O(a),O(b)],cut(E),
  gen(x,intro(cases(E(x),le(b,a),subEven,
    change(E,0,x,sym(subZero(a,b,x,opposite(b,a))),witness(0))))))

const product=mul(a,b)
const factorOdd=side=>apply('odd_of_dvd_nat',[side?a:b,product],
  ['hyp',side?factorLeft(a,b):factorRight(a,b)])
lemma('nat_odd_of_mul_left',[a,b],[O(product)],O(a),factorOdd(true))
lemma('nat_odd_of_mul_right',[a,b],[O(product)],O(b),factorOdd(false))
const someEven=forward(E(product),either(E(a),E(b)),use('nat_even_mul',a,b))
lemma('nat_odd_mul',[a,b],[],iff(O(product),and(O(a),O(b))),
  both(intro(both(factorOdd(true),factorOdd(false))),intro(odd(product,intro(mp(E(b),
    noEven(b,right(O(a))),mp(neg(E(a)),someEven,noEven(a,left(O(b))))))))))

// Unequal parity is equivalently O(a) ↔ E(b), in either orientation.
const swap=p=>both(intro(fromNoOdd(a,intro(mp(E(b),noEven(b),forward(O(a),E(b),p))))),
  intro(odd(b,intro(mp(O(a),noOdd(a),reverse(O(a),E(b),p))))))
const unequal=neg(same),equal=both(intro('hyp'),intro('hyp'))
const neither=both(intro(contradict(E(a),noEven(a))),intro(contradict(E(b))))
const sinceDifferent=both(intro(['dne',intro(mp(same,'hyp',neither))]),
  intro(odd(a,intro(mp(same,'hyp',equal)))))
const soDifferent=intro(cases('bot',E(a),
  mp(E(a),noEven(a,reverse(O(a),E(b),'hyp',forward(E(a),E(b))))),
  mp(E(a),'hyp',reverse(E(a),E(b),'hyp',forward(O(a),E(b),'hyp',odd(a))))))
lemma('opposite_parity',[a,b],[],iff(unequal,cross(a,b)),both(intro(sinceDifferent),intro(soDifferent)))
const crossTest=use('opposite_parity',a,b)
const fromCross=p=>reverse(unequal,cross(a,b),crossTest,p)
const toCross=p=>forward(unequal,cross(a,b),crossTest,p)
const otherTest=f=>both(intro(swap(forward(f,cross(a,b)))),
  intro(reverse(f,cross(a,b),'hyp',both(
    intro(fromNoOdd(b,intro(mp(E(a),noEven(a),forward(O(b),E(a)))))),
    intro(odd(a,intro(mp(O(b),noOdd(b),reverse(O(b),E(a))))))))))

const addCross=iff(O(sum),cross(a,b))
lemma('nat_odd_add',[a,b],[],addCross,
  both(intro(toCross(intro(mp(E(sum),noEven(sum),sumEven(a,b))))),
    intro(odd(sum,intro(mp(same,fromCross(),evenSum(a,b)))))))
lemma('nat_odd_add_prime',[a,b],[],iff(O(sum),cross(b,a)),
  have(addCross,use('nat_odd_add',a,b),otherTest(O(sum))))
lemma('nat_ne_of_odd_add',[a,b],[O(sum)],neg(eq(a,b)),
  intro(mp(E(sum),noEven(sum),witness(b,congr(t,add(t,b),a,b)))))

const subCross=iff(cut(O),cross(a,b))
const counter=readSub(a,b,x,mp(E(x),
  noEven(x,invoke([z],[sub(a,b,z)],O(z),[x])),
  invoke([z],[sub(a,b,z)],E(z),[x],[],reverse(cut(E),same,old))))
const subEqv=gen(y,intro(change(E,x,y,apply('sub_unique',[a,b,x,y]),'hyp')))
lemma('nat_odd_sub',[a,b],[le(b,a)],subCross,
  both(intro(toCross(intro(counter))),intro(gen(x,intro(odd(x,intro(
    mp(same,fromCross(),forward(cut(E),same,old,subEqv)))))))))
lemma('nat_odd_sub_prime',[a,b],[le(b,a)],iff(cut(O),cross(b,a)),
  have(subCross,apply('nat_odd_sub',[a,b]),otherTest(cut(O))))
lemma('nat_odd_sub_even',[a,b],[le(b,a),O(a),E(b)],cut(O),
  reverse(cut(O),cross(a,b),apply('nat_odd_sub',[a,b]),equal))
lemma('nat_even_sub_odd',[a,b],[le(b,a),E(a),O(b)],cut(O),
  reverse(cut(O),cross(b,a),apply('nat_odd_sub_prime',[a,b]),equal))
