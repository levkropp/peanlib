import {vars,s,add,mul,eq,imp,all,gen,intro,intros,pack,lemma,apply,use,invoke} from './calculus.mjs'
import {change} from './order.mjs'
import {power as P,gcd as G,remainder as R} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {forward} from './divisibility.mjs'
import {samePower} from './recursion.mjs'
import {readR} from './mod-order.mjs'
import {sameG,flipG} from './euclid.mjs'
import {mulDivides} from './scaling.mjs'

const [a,b,c,d,e,g,x,y,z,r]=vars('a b c d e gcd value other z remainder')

lemma('norm_pow_one',[a,x],[P(a,1,x)],eq(x,a),
  samePower(a,1,x,a,'hyp',use('power_at_one',a)))
lemma('norm_pow_zero',[a,x],[P(a,0,x)],eq(x,1),apply('power_at_zero',[a,x]))
lemma('norm_one_pow',[a,x],[P(1,a,x)],eq(x,1),
  samePower(1,a,x,1,'hyp',use('power_one_base',a)))
lemma('norm_zero_pow',[a,x],[P(0,s(a),x)],eq(x,0),apply('power_zero_base',[a,x]))

const remZero=(b,a)=>all(r,imp(R(b,a,r),eq(r,0)))
lemma('dvd_of_mod_zero',[a,b],[remZero(b,a)],dvd(a,b),
  readR(b,a,x,forward(eq(x,0),dvd(a,b),apply('remainder_eq_zero_iff_dvd',[b,a,x]),
    invoke([r],[R(b,a,r)],eq(r,0),[x]))))
const divides=(a,b)=>apply('dvd_of_mod_zero',[a,b])
lemma('norm_gcd_dvd_left',[a,b],[remZero(b,a)],all(g,imp(G(a,b,g),eq(g,a))),
  gen(g,intro(sameG(a,b,g,a,'hyp',apply('gcd_of_dvd',[a,b],[divides(a,b)])))))
lemma('norm_gcd_dvd_right',[a,b],[remZero(a,b)],all(g,imp(G(a,b,g),eq(g,b))),
  gen(g,intro(sameG(a,b,g,b,'hyp',flipG(b,a,b,apply('gcd_of_dvd',[b,a],[divides(b,a)]))))))

const balanced=(a,b,c,d,e)=>eq(mul(c,e),add(mul(b,d),a))
lemma('gcd_of_positive_bezout',[a,b,c,d,e],[dvd(a,b),dvd(a,c),balanced(a,b,c,d,e)],G(b,c,a),
  pack('hyp','hyp',gen(x,intros(2,apply('dvd_remove_left',[x,mul(b,d),a],[
    mulDivides(x,b,d),change(t=>dvd(x,t),mul(c,e),add(mul(b,d),a),'hyp',mulDivides(x,c,e))])))))
const finish=(b,c,a,p)=>gen(g,intro(sameG(b,c,g,a,'hyp',p)))
const derive=(a,b,c,d,e,p,q)=>apply('gcd_of_positive_bezout',[a,b,c,d,e],[p,q])
const numeric=(a,b,c,d,e)=>derive(a,b,c,d,e,divides(a,b),divides(a,c))
const one=(a,b,c,d)=>derive(1,a,b,c,d,use('one_divides',a),use('one_divides',b))

lemma('norm_gcd_left',[a,b,c,d,e],[remZero(b,a),remZero(c,a),balanced(a,b,c,d,e)],
  all(g,imp(G(b,c,g),eq(g,a))),finish(b,c,a,numeric(a,b,c,d,e)))
lemma('norm_coprime_left',[a,b,c,d],[balanced(1,a,b,c,d)],
  all(g,imp(G(a,b,g),eq(g,1))),finish(a,b,1,one(a,b,c,d)))
lemma('norm_gcd_right',[a,b,c,d,e],[remZero(b,a),remZero(c,a),balanced(a,c,b,e,d)],
  all(g,imp(G(b,c,g),eq(g,a))),finish(b,c,a,flipG(c,b,a,numeric(a,c,b,e,d))))
lemma('norm_coprime_right',[a,b,c,d],[balanced(1,b,a,d,c)],
  all(g,imp(G(a,b,g),eq(g,1))),finish(a,b,1,flipG(b,a,1,one(b,a,d,c))))
