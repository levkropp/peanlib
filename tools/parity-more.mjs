import {vars,add,mul,eq,neg,imp,all,ex,gen,intro,mp,both,witness,via,sym,rw,lemma,apply,use,
  have,invoke,cases} from './calculus.mjs'
import {remainder as R,even,sub} from './graphs.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {iff,forward,reverse} from './divisibility.mjs'
import {readQ,readR,sameRemainder,identity} from './mod-order.mjs'
import {inc} from './log-division.mjs'
import {readRem,remIs} from './parity.mjs'
import {isOdd,evenDvd,toParity} from './even.mjs'

const [a,b,x,y,q,r]=vars('a b residue next quotient result')
const twice=n=>mul(2,n),bit=n=>inc(twice(n))
const modParity=toParity(r,a,apply('nat_mod_eq_of_dvd',[2,b,r,a],
  [evenDvd(b),sameRemainder(a,b,r)]))
const modEv=all(r,imp(R(a,b,r),even(r)))
const lower=gen(r,intro(reverse(even(r),even(a),modParity)))
lemma('even_mod_even',[a,b],[even(a),even(b)],modEv,lower)
lemma('even_mod_even_iff',[a,b],[even(b)],iff(modEv,even(a)),
  both(intro(readR(a,b,r,forward(even(r),even(a),modParity,
    invoke([x],[R(a,b,x)],even(x),[r])))),intro(lower)))

const value=add(twice(q),r)
const halfId=sym(identity(a,2,q,r))
lemma('nat_even_or_odd_witness',[a],[],ex(q,either(eq(a,twice(q)),eq(a,bit(q)))),
  readQ(a,2,q,readR(a,2,r,witness(q,intro(
    have(eq(r,1),mp(neg(eq(r,0)),apply('remainder_two_cases',[a,r]),
      intro(mp(eq(a,twice(q)),'hyp',via(value,halfId,rw(r,0,'hyp'))))),
      via(value,halfId,rw(r,1,'hyp'))))))))

const modZero=(a,x,p)=>readRem(a,2,0,x,forward(even(a),remIs(a,2,0),use('nat_even_iff',a),p))
const modOne=(a,x,p)=>readRem(a,2,1,x,isOdd(a,p))
const step=use('nat_even_add_one',a)
const switches=eq(add(x,y),1)
lemma('nat_mod_two_add_succ_mod_two',[a,x,y],[R(a,2,x),R(inc(a),2,y)],switches,
  cases(switches,even(a),
    via(add(0,1),apply('linear_add_congr',[x,y,0,1],
      [modZero(a,x),modOne(inc(a),y,intro(mp(even(a),forward(even(inc(a)),neg(even(a)),step))))]),'ring'),
    via(add(1,0),apply('linear_add_congr',[x,y,1,0],
      [modOne(a,x),modZero(inc(a),y,reverse(even(inc(a)),neg(even(a)),step))]),'ring')))
lemma('nat_succ_mod_two_add_mod_two',[a,y,x],[R(inc(a),2,y),R(a,2,x)],eq(add(y,x),1),
  via(add(x,y),'ring',apply('nat_mod_two_add_succ_mod_two',[a,x,y])))
lemma('nat_not_even_bit1',[a],[],neg(even(bit(a))),
  intro(mp(dvd(2,bit(a)),use('nat_not_two_dvd_bit1',a),evenDvd(bit(a)))))
lemma('nat_not_even_two_mul_add_one',[a],[],neg(even(bit(a))),use('nat_not_even_bit1',a))
lemma('nat_two_dvd_mul_add_one',[a],[],dvd(2,mul(a,inc(a))),
  evenDvd(mul(a,inc(a)),use('nat_even_mul_succ_self',a)))
lemma('nat_two_dvd_mul_sub_one',[a,x],[sub(a,1,x)],dvd(2,mul(a,x)),
  evenDvd(mul(a,x),apply('nat_even_mul_pred_self',[a,x])))
