import {vars,eq,add,mul,s,via,lemma,congr,sym} from './calculus.mjs'

const [a,b,c,d,u,v,z,t]=vars('a b c d u v z t')
for(const [name,f] of [['linear_add_congr',add],['linear_mul_congr',mul]]){
  lemma(name,[a,b,u,v],[eq(a,u),eq(b,v)],eq(f(a,b),f(u,v)),
    via(f(u,b),congr(t,f(t,b),a,u),congr(t,f(u,t),b,v)))
}
lemma('succ_eq_one_add',[a],[],eq(s(a),add(1,a)),'ring')

// A column is a coefficient times one variable, followed by the rest
// of the linear form. The two side conditions carry checked arithmetic.
const col=(k,x)=>add(mul(k,z),x)
lemma('linear_add_column',[a,b,c,d,u,v,z],[eq(add(a,b),u),eq(add(c,d),v)],
  eq(add(col(a,c),col(b,d)),col(u,v)),
  via(col(add(a,b),add(c,d)),'ring',col(u,add(c,d)),
    congr(t,col(t,add(c,d)),add(a,b),u),congr(t,col(u,t),add(c,d),v)))
lemma('linear_scale_column',[a,b,c,u,v,z],[eq(mul(a,b),u),eq(mul(a,c),v)],
  eq(mul(a,col(b,c)),col(u,v)),
  via(col(mul(a,b),mul(a,c)),'ring',col(u,mul(a,c)),
    congr(t,col(t,mul(a,c)),mul(a,b),u),congr(t,col(u,t),mul(a,c),v)))
lemma('linear_zero_column',[z,a,b],[eq(a,b)],eq(a,col(0,b)),
  via(b,'hyp',sym('ring')))
