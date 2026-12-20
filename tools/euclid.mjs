import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modEq as M,sub,remainder as R,quotient as Q,coprime as C,gcd as G,lcm as L} from './graphs.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {pos,iff,factor,forward,reverse,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {mtrans,msym,changeM,sameMod} from './modular.mjs'
import {congruentDvd} from './mod-cancel.mjs'
import {identity,readQ,readR,sameRemainder,remBound,residuesEqual} from './mod-order.mjs'

const [a,b,c,d,g,h,x,y,z,r,k,n,u,w,t,m]=vars(
  'a b c divisor gcd secondGcd x y z remainder k bound first second temporary modulus')
export const dividesThrough=(a,b,c,p,q)=>apply('dvd_trans',[a,b,c],[p,q])
export const sameDivisors=(a,b,p,q)=>apply('dvd_antisymm',[a,b],[p,q])
export const selfDvd=a=>use('divides_self',a)
export const dvdZero=a=>use('divides_zero',a)
export const greatest=(a,b,g)=>{
  const i=v('divisor')
  return all(i,impl(dvd(i,a),dvd(i,b),dvd(i,g)))
}
export const ga=(a,b,g,p)=>left(and(dvd(g,b),greatest(a,b,g)),p)
export const gb=(a,b,g,p)=>left(greatest(a,b,g),right(dvd(g,a),p))
export const intoG=(a,b,g,d,x,y,p)=>{
  const i=v('divisor')
  return invoke([i],[dvd(i,a),dvd(i,b)],dvd(i,g),[d],[x,y],right(dvd(g,b),right(dvd(g,a),p)))
}
export const useG=(a,b,g,body)=>obtain(g,G(a,b,g),use('gcd_total',a,b),body)
export const commonOne=(a,b,d,x,y,p)=>{
  const i=v('divisor')
  return invoke([i],[dvd(i,a),dvd(i,b)],eq(i,1),[d],[x,y],p)
}
lemma('gcd_dvd_left',[a,b,g],[G(a,b,g)],dvd(g,a),ga(a,b,g))
lemma('gcd_dvd_right',[a,b,g],[G(a,b,g)],dvd(g,b),gb(a,b,g))
lemma('dvd_gcd',[a,b,g,d],[G(a,b,g),dvd(d,a),dvd(d,b)],dvd(d,g),intoG(a,b,g,d))
lemma('gcd_unique',[a,b,g,h],[G(a,b,g),G(a,b,h)],eq(g,h),
  sameDivisors(g,h,intoG(a,b,h,g,ga(a,b,g),gb(a,b,g)),intoG(a,b,g,h,ga(a,b,h),gb(a,b,h))))
export const sameG=(a,b,g,h,p,q)=>apply('gcd_unique',[a,b,g,h],[p,q])
lemma('gcd_symm',[a,b,g],[G(a,b,g)],G(b,a,g),
  pack(gb(a,b,g),ga(a,b,g),gen(d,intros(2,intoG(a,b,g,d)))))
export const flipG=(a,b,g,p)=>apply('gcd_symm',[a,b,g],[p])
lemma('gcd_zero_left',[b],[],G(0,b,b),pack(dvdZero(b),selfDvd(b),gen(d,intros(2,'hyp'))))
lemma('gcd_zero_right',[a],[],G(a,0,a),flipG(0,a,a,use('gcd_zero_left',a)))
lemma('gcd_self',[a],[],G(a,a,a),pack(selfDvd(a),selfDvd(a),gen(d,intros(2,'hyp'))))
lemma('gcd_of_dvd',[a,b],[dvd(a,b)],G(a,b,a),pack(selfDvd(a),'hyp',gen(d,intros(2,'hyp'))))

// Congruence preserves every common divisor, hence also the greatest.
lemma('gcd_of_mod_eq',[m,a,b,g],[M(m,a,b),G(a,m,g)],G(b,m,g),
  pack(congruentDvd(m,a,b,g,'hyp',gb(a,m,g),ga(a,m,g)),gb(a,m,g),
    gen(d,intros(2,intoG(a,m,g,d,congruentDvd(m,b,a,d,msym(m,a,b)))))))
export const gTransfer=(m,a,b,g,p,q)=>apply('gcd_of_mod_eq',[m,a,b,g],[p,q])
lemma('gcd_remainder_step',[a,b,r,g],[R(b,a,r),G(r,a,g)],G(a,b,g),
  flipG(b,a,g,gTransfer(a,r,b,g,sameRemainder(b,a,r))))

// Strong induction on the first argument, implemented by ordinary PA
// induction on an upper bound. The recursive input is b % a, strictly
// smaller than a whenever a is positive.
const total=(a,b)=>{const j=v('gcd');return ex(j,G(a,b,j))}
const bound=n=>every([a,b],imp(le(a,n),total(a,b)))
const atZero=p=>witness(b,change(t=>G(t,b,b),0,a,sym(p),use('gcd_zero_left',b)))
const smaller=unsucc(r,n,ltLe(r,a,s(n),remBound(b,a,r,pos(a))))
const recursive=invoke([u,w],[le(u,n)],total(u,w),[r,a],[smaller])
const descent=readR(b,a,r,obtain(g,G(r,a,g),recursive,
  witness(g,apply('gcd_remainder_step',[a,b,r,g]))))
const below=d=>gens([a,b],intro(d))
lemma('gcd_bounded',[],[],all(n,bound(n)),induct(n,
  below(atZero(apply('rp_zero_equal',[a]))),
  below(cases(total(a,b),eq(a,0),atZero('hyp'),descent))))
lemma('gcd_total',[a,b],[],total(a,b),
  invoke([n,u,w],[le(u,n)],total(u,w),[a,a,b],[refl(a)],use('gcd_bounded')))

lemma('coprime_iff_gcd_one',[a,b,g],[G(a,b,g)],iff(C(a,b),eq(g,1)),
  both(intro(commonOne(a,b,g,ga(a,b,g),gb(a,b,g))),
    intro(gen(d,intros(2,apply('dvd_one',[d],[change(t=>dvd(d,t),g,1,'hyp',intoG(a,b,g,d))]))))))
lemma('nat_gcd_greatest',[a,b,c],[dvd(c,a),dvd(c,b),greatest(a,b,c)],all(g,imp(G(a,b,g),eq(c,g))),
  gen(g,intro(sameG(a,b,c,g,pack('hyp','hyp','hyp')))))
lemma('nat_mod_eq_gcd_eq',[m,a,b],[M(m,a,b)],
  every([g,h],impl(G(a,m,g),G(b,m,h),eq(g,h))),
  gens([g,h],intros(2,sameG(b,m,g,h,gTransfer(m,a,b,g)))))
const associate=(b,c,g,h,x,y)=>{
  const ha=dividesThrough(h,g,a,ga(g,c,h),ga(a,b,g))
  const hb=dividesThrough(h,g,b,ga(g,c,h),gb(a,b,g))
  return intoG(x,b,y,h,intoG(a,c,x,h,ha,gb(g,c,h)),hb)
}
lemma('nat_gcd_right_comm',[a,b,c,g,h,x,y],
  [G(a,b,g),G(g,c,h),G(a,c,x),G(x,b,y)],eq(h,y),
  sameDivisors(h,y,associate(b,c,g,h,x,y),associate(c,b,x,y,g,h)))
