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
import {dividesThrough,sameDivisors,selfDvd,dvdZero,ga,gb,intoG,useG,
  commonOne,sameG,flipG,gTransfer} from './euclid.mjs'
import {mulCancel} from './mod-cancel.mjs'
import {flipC} from './coprime.mjs'
import {intoScaled,mulDivides,dividesMul,factorLeft,factorRight,
  scaleDvd,unscaleDvd,cancelCoprime} from './scaling.mjs'

const [a,b,c,d,g,h,k,x,y,q,w,j,t,m,n,l]=vars(
  'a b c d gcd second k x y quotient w j temporary m n lcm')
const product=mul(a,b),gl=mul(g,l)
const minimal=(a,b,l)=>{
  const u=v('multiple')
  return all(u,impl(dvd(a,u),dvd(b,u),dvd(l,u)))
}
export const la=(a,b,l,d)=>left(and(dvd(b,l),minimal(a,b,l)),d)
export const lb=(a,b,l,d)=>left(minimal(a,b,l),right(dvd(a,l),d))
export const outL=(a,b,l,m,x,y,p)=>{
  const i=v('multiple')
  return invoke([i],[dvd(a,i),dvd(b,i)],dvd(l,i),[m],[x,y],right(dvd(b,l),right(dvd(a,l),p)))
}
export const useL=(a,b,l,body)=>obtain(l,L(a,b,l),use('lcm_total',a,b),body)
lemma('dvd_lcm_left',[a,b,l],[L(a,b,l)],dvd(a,l),la(a,b,l))
lemma('dvd_lcm_right',[a,b,l],[L(a,b,l)],dvd(b,l),lb(a,b,l))
lemma('lcm_dvd',[a,b,l,d],[L(a,b,l),dvd(a,d),dvd(b,d)],dvd(l,d),outL(a,b,l,d))
lemma('lcm_unique',[a,b,l,h],[L(a,b,l),L(a,b,h)],eq(l,h),
  sameDivisors(l,h,outL(a,b,l,h,la(a,b,h),lb(a,b,h)),outL(a,b,h,l,la(a,b,l),lb(a,b,l))))
export const sameL=(a,b,l,h,p,q)=>apply('lcm_unique',[a,b,l,h],[p,q])
lemma('lcm_symm',[a,b,l],[L(a,b,l)],L(b,a,l),
  pack(lb(a,b,l),la(a,b,l),gen(d,intros(2,outL(a,b,l,d)))))
lemma('lcm_of_dvd',[a,b],[dvd(a,b)],L(a,b,b),pack('hyp',selfDvd(b),gen(d,intros(2,'hyp'))))

// The product divided by the gcd satisfies the universal property.
// For gcd zero use the zero-divisor convention for the quotient.
const gcdDiv=mulDivides(g,a,b,ga(a,b,g))
const prodEq=apply('mul_quotient_of_dvd',[g,product,l],[gcdDiv])
const lZero=apply('quotient_zero_divisor',[product,l],[
  change(t=>Q(product,t,l),g,0,'hyp','hyp')])
const zeroLeast=change(t=>L(a,b,t),0,l,sym(lZero),
  pack(dvdZero(a),dvdZero(b),gen(d,intros(2,change(t=>dvd(t,d),g,0,'hyp',
    dividesThrough(g,a,d,ga(a,b,g)))))))
const lift=(left,u,v)=>factor(g,v,x,witness(x,mulCancel(mul(u,x),l,g,
  via(left?mul(a,mul(g,x)):mul(mul(g,x),b),'ring',
    product,congr(t,left?mul(a,t):mul(t,b),mul(g,x),v),
    gl,sym(prodEq),'ring'))),left?gb(a,b,g):ga(a,b,g))
const reduces=intoScaled(a,b,g,x,b,
  change(t=>dvd(b,t),d,mul(x,a),via(mul(a,x),sym(),'ring'),'hyp'),factorRight(x,b))
const leastEq=via(mul(gl,y),'ring',mul(product,y),congr(t,mul(t,y),gl,product,prodEq),
  mul(a,mul(b,y)),'ring',mul(a,mul(x,g)),congr(t,mul(a,t),mul(b,y),mul(x,g)),
  mul(mul(a,x),g),'ring',congr(t,mul(t,g),mul(a,x),d))
const least=gen(d,intros(2,factor(a,d,x,factor(b,mul(x,g),y,
  witness(y,mulCancel(mul(l,y),d,g,leastEq)),reduces))))
lemma('lcm_of_gcd',[a,b,g,l],[G(a,b,g),Q(product,g,l)],L(a,b,l),
  cases(L(a,b,l),eq(g,0),zeroLeast,pack(lift(true,a,b),lift(false,b,a),least)))
lemma('lcm_total',[a,b],[],ex(l,L(a,b,l)),
  useG(a,b,g,readQ(product,g,l,witness(l,apply('lcm_of_gcd',[a,b,g,l])))))
const recoverL=apply('lcm_of_gcd',[a,b,g,k])
lemma('gcd_mul_lcm',[a,b,g,l],[G(a,b,g),L(a,b,l)],eq(gl,product),
  readQ(product,g,k,via(mul(g,k),congr(t,mul(g,t),l,k,sameL(a,b,l,k,'hyp',recoverL)),
    apply('mul_quotient_of_dvd',[g,product,k],[gcdDiv]))))
lemma('lcm_of_coprime',[a,b],[C(a,b)],L(a,b,product),
  apply('lcm_of_gcd',[a,b,1,product],[apply('gcd_one_of_coprime',[a,b]),
    apply('division_quotient',[product,1,product,0],[both(posSucc(0),'ring')])]))
lemma('nat_coprime_lcm_eq_mul',[a,b],[C(a,b)],all(l,imp(L(a,b,l),eq(l,product))),
  gen(l,intro(sameL(a,b,l,product,'hyp',apply('lcm_of_coprime',[a,b])))))
lemma('nat_dvd_lcm_of_dvd_left',[a,b],[dvd(a,b)],
  every([c,l],imp(L(b,c,l),dvd(a,l))),gens([c,l],intro(dividesThrough(a,b,l,'hyp',la(b,c,l)))))
lemma('nat_dvd_lcm_of_dvd_right',[a,b],[dvd(a,b)],
  every([c,l],imp(L(c,b,l),dvd(a,l))),gens([c,l],intro(dividesThrough(a,b,l,'hyp',lb(c,b,l)))))
const divides=all(l,imp(L(a,b,l),dvd(l,c)))
for(const [side,u,get] of [['left',b,lb],['right',a,la]]){
  lemma('nat_dvd_of_lcm_'+side+'_dvd',[a,b,c],[divides],dvd(u,c),
    useL(a,b,l,dividesThrough(u,l,c,get(a,b,l),invoke([j],[L(a,b,j)],dvd(j,c),[l]))))
}

// Two congruences impose divisibility by their lcm on the gap. We split
// on the order of the endpoints so no signed subtraction is needed.
export const gapIff=(m,a,b,x,e)=>apply('mod_eq_gap',[m,a,b,x],[e])
export const readGap=(m,a,b,x,d,e)=>forward(M(m,a,b),dvd(m,x),gapIff(m,a,b,x,e),d)
export const writeGap=(m,a,b,x,d,e)=>reverse(M(m,a,b),dvd(m,x),gapIff(m,a,b,x,e),d)
const rising=(c,d,p,q,r)=>gap(x,c,d,writeGap(l,c,d,x,
  outL(a,b,l,x,readGap(a,c,d,x,p),readGap(b,c,d,x,q))),r)
lemma('mod_eq_lcm',[a,b,c,d,l],[M(a,c,d),M(b,c,d),L(a,b,l)],M(l,c,d),
  cases(M(l,c,d),le(c,d),rising(c,d),
    msym(l,d,c,rising(d,c,msym(a,c,d),msym(b,c,d),opposite(c,d)))))
lemma('nat_mod_lcm',[a,b,c,d],[M(b,c,d),M(a,c,d)],all(l,imp(L(b,a,l),M(l,c,d))),
  gen(l,intro(apply('mod_eq_lcm',[b,a,c,d,l]))))
const combined=and(M(c,a,b),M(d,a,b)),md=mul(c,d)
lemma('nat_mod_eq_and_mod_eq_iff_mod_eq_mul',[a,b,c,d],[C(c,d)],iff(combined,M(md,a,b)),
  both(intro(apply('mod_eq_lcm',[c,d,a,b,md],
    [left(M(d,a,b)),right(M(c,a,b)),apply('lcm_of_coprime',[c,d])])),
    intro(both(apply('nat_mod_eq_of_dvd',[c,md,a,b],[factorLeft(c,d)]),
      apply('nat_mod_eq_of_dvd',[d,md,a,b],[factorRight(c,d)])))))
