import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modEq as M,sub,remainder as R,division as D,quotient as Q} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {pos,iff,factor,forward,reverse,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {rzero,qzero,remWitness} from './division.mjs'
import {mtrans,msym,changeM,sameMod} from './modular.mjs'

const [m,a,b,d,x,y,z,h,k,u,w,t,j,g,q,r,s1,s2]=vars(
  'modulus a b factor x y z hypothesis k u w temporary j g quotient remainder first second')
const addEq=(a,b,x)=>eq(add(a,x),b)
const toGap=(m,a,b,x,p='hyp',e='hyp')=>forward(M(m,a,add(a,x)),dvd(m,x),
  use('nat_left_mod_eq_add_iff',m,a,x),change(t=>M(m,a,t),b,add(a,x),sym(e),p))
const fromGap=(m,a,b,x,p='hyp',e='hyp')=>change(t=>M(m,a,t),add(a,x),b,e,
  reverse(M(m,a,add(a,x)),dvd(m,x),use('nat_left_mod_eq_add_iff',m,a,x),p))

lemma('mod_eq_gap',[m,a,b,x],[addEq(a,b,x)],iff(M(m,a,b),dvd(m,x)),
  both(intro(toGap(m,a,b,x)),intro(fromGap(m,a,b,x))))
const cut=(m,a,b,x)=>all(x,imp(sub(b,a,x),dvd(m,x)))
lemma('nat_mod_eq_dvd_prime',[m,a,b],[M(m,a,b)],cut(m,a,b,x),
  gen(x,intro(cases(dvd(m,x),le(a,b),toGap(m,a,b,x,'hyp',subEq(b,a,x)),
    change(t=>dvd(m,t),0,x,sym(subZero(b,a,x,opposite(a,b))),use('divides_zero',m))))))
lemma('nat_mod_eq_iff_dvd_prime',[m,a,b],[le(a,b)],iff(M(m,a,b),cut(m,a,b,x)),
  both(use('nat_mod_eq_dvd_prime',m,a,b),
    intro(obtain(x,sub(b,a,x),use('sub_total',b,a),fromGap(m,a,b,x,
      mp(sub(b,a,x),spec(u,imp(sub(b,a,u),dvd(m,u)),x)),subEq(b,a,x))))))
const shift=(m,a,b,k)=>eq(b,add(a,mul(m,k)))
lemma('nat_mod_eq_iff_exists_eq_add',[m,a,b],[le(a,b)],iff(M(m,a,b),ex(k,shift(m,a,b,k))),
  both(intro(gap(x,a,b,factor(m,x,k,witness(k,via(add(a,x),sym(),
    congr(t,add(a,t),x,mul(m,k),sym()))),toGap(m,a,b,x)))),
    intro(obtain(k,shift(m,a,b,k),'hyp',fromGap(m,a,b,mul(m,k),witness(k,'rfl'),sym())))))

lemma('nat_mod_eq_add_le_of_lt',[m,a,b],[M(m,a,b),lt(a,b)],le(add(a,m),b),
  gap(x,a,b,have(neg(eq(x,0)),intro(mp(eq(a,b),ne(a,b),
    via(add(a,0),'ring',add(a,x),congr(t,add(a,t),0,x,sym()),'hyp'))),
    trans(add(a,m),add(a,x),b,plus(a,a,m,x,refl(a),dvdLE(m,x,toGap(m,a,b,x))),fromEq(add(a,x),b,'hyp'))),
    weaken(a,b)))
lemma('nat_mod_eq_le_of_lt_add',[m,a,b],[M(m,a,b),lt(a,add(b,m))],le(a,b),
  ['dne',intro(conflict(a,add(b,m),'hyp',apply('nat_mod_eq_add_le_of_lt',[m,b,a],[msym(m,a,b),notLe(a,b)])))])
const close=(m,a,b,p)=>apply('nat_mod_eq_le_of_lt_add',[m,a,b],
  [p,ltLe(a,m,add(b,m),'hyp',witness(b))])
lemma('nat_mod_eq_eq_of_lt_of_lt',[m,a,b],[M(m,a,b),lt(a,m),lt(b,m)],eq(a,b),
  eqLE(a,b,close(m,a,b),close(m,b,a,msym(m,a,b))))

const reduce=(m,a,x)=>witnesses([1,0],via(add(m,x),'ring',a,subEq(a,m,x),'ring'))
const modSub=(m,a,b,x)=>all(x,imp(sub(a,m,x),M(m,x,b)))
lemma('nat_sub_modulus_mod_eq_iff',[m,a,b],[le(m,a)],iff(modSub(m,a,b,x),M(m,a,b)),
  both(intro(obtain(x,sub(a,m,x),use('sub_total',a,m),
    mtrans(m,a,x,b,msym(m,x,a,reduce(m,a,x)),
      mp(sub(a,m,x),spec(k,imp(sub(a,m,k),M(m,k,b)),x))))),
    intro(gen(x,intro(mtrans(m,x,a,b,reduce(m,a,x)))))))
const subMod=(m,a,b,x)=>all(x,imp(sub(b,m,x),M(m,a,x)))
lemma('nat_mod_eq_sub_modulus_iff',[m,a,b],[le(m,b)],iff(subMod(m,a,b,x),M(m,a,b)),
  both(intro(obtain(x,sub(b,m,x),use('sub_total',b,m),
    mtrans(m,a,x,b,mp(sub(b,m,x),spec(k,imp(sub(b,m,k),M(m,a,k)),x)),reduce(m,b,x)))),
    intro(gen(x,intro(mtrans(m,a,b,x,'hyp',msym(m,x,b,reduce(m,b,x))))))))
lemma('nat_mod_eq_difference',[a,b],[le(b,a)],all(x,imp(sub(a,b,x),M(x,a,b))),
  gen(x,intro(witnesses([0,1],via(a,'ring',add(b,x),sym(subEq(a,b,x)),'ring')))))

// Quotient and remainder graphs include modulus zero. These PA lemmas
// connect the balanced-multiple encoding to the remainder definition.
export const identity=(n,m,q,r,p,g)=>apply('quot_rem_identity',[n,m,q,r],[p,g])
export const readQ=(a,m,q,body)=>obtain(q,Q(a,m,q),use('quotient_total',a,m),body)
export const readR=(a,m,r,body)=>obtain(r,R(a,m,r),use('remainder_total',a,m),body)
lemma('nat_mod_mod_eq',[a,m,x],[R(a,m,x)],M(m,x,a),
  readQ(a,m,q,witnesses([q,0],via(add(mul(m,q),x),'ring',a,identity(a,m,q,x),'ring'))))
export const sameRemainder=(a,m,x,d)=>apply('nat_mod_mod_eq',[a,m,x],[d])
export const remBound=(a,m,x,h,d)=>{
  const q=v('quotient')
  return left(ex(q,eq(add(mul(m,q),x),a)),remWitness(a,m,x,h,d))
}
const positive=(b,m,h)=>leLt(0,b,m,zero(b),h)
lemma('nat_mod_eq_of_mod_eq',[a,b,m],[M(m,a,b),lt(b,m)],all(x,imp(R(a,m,x),eq(x,b))),
  gen(x,intro(apply('nat_mod_eq_eq_of_lt_of_lt',[m,x,b],[
    mtrans(m,x,a,b,sameRemainder(a,m,x)),remBound(a,m,x,positive(b,m))]))))
const hzero=change(t=>M(t,a,b),m,0,'hyp','hyp')
const zeroEq=forward(M(0,a,b),eq(a,b),use('nat_mod_eq_zero_iff',a,b),hzero)
const ltCompare=apply('nat_mod_eq_eq_of_lt_of_lt',[m,x,y],[
  mtrans(m,x,a,y,sameRemainder(a,m,x),
    mtrans(m,a,b,y,'hyp',msym(m,y,b,sameRemainder(b,m,y)))),
  remBound(a,m,x,pos(m)),remBound(b,m,y,pos(m))])
lemma('mod_eq_iff_remainders',[m,a,b,x,y],[R(a,m,x),R(b,m,y)],iff(M(m,a,b),eq(x,y)),
  both(intro(cases(eq(x,y),eq(m,0),via(a,rzero(a,m,x),b,zeroEq,sym(rzero(b,m,y))),ltCompare)),
    intro(mtrans(m,a,x,b,msym(m,x,a,sameRemainder(a,m,x)),
      change(t=>M(m,t,b),y,x,sym(),sameRemainder(b,m,y))))))
export const residuesEqual=(m,a,b,x,y,p,q,r)=>forward(M(m,a,b),eq(x,y),
  apply('mod_eq_iff_remainders',[m,a,b,x,y],[q,r]),p)
export const residuesCongruent=(m,a,b,x,y,p,q,r)=>reverse(M(m,a,b),eq(x,y),
  apply('mod_eq_iff_remainders',[m,a,b,x,y],[q,r]),p)

const eqDiv=(m,a,b,x,y)=>every([x,y],impl(Q(a,m,x),Q(b,m,y),eq(x,y)))
const dg=eqDiv(m,a,b,x,y)
const sameQ=invoke([u,w],[Q(a,m,u),Q(b,m,w)],eq(u,w),[x,y])
const decompose=via(add(mul(m,x),z),sym(identity(a,m,x,z)),
  add(mul(m,y),z),congr(t,add(mul(m,t),z),x,y,sameQ),
  add(mul(m,y),r),congr(t,add(mul(m,y),t),z,r,residuesEqual(m,a,b,z,r)),identity(b,m,y,r))
lemma('nat_ext_div_mod_eq',[m,a,b],[dg,M(m,a,b)],eq(a,b),
  readQ(a,m,x,readQ(b,m,y,readR(a,m,z,readR(b,m,r,decompose)))))
lemma('nat_ext_div_mod_eq_iff',[m,a,b],[],iff(eq(a,b),and(dg,M(m,a,b))),
  both(intro(both(gens([x,y],intros(2,apply('quotient_unique',[b,m,x,y],[
    change(t=>Q(t,m,x),a,b,'hyp','hyp')]))),sameMod(m,a,b,'hyp'))),
    intro(apply('nat_ext_div_mod_eq',[m,a,b],[left(M(m,a,b)),right(dg)]))))
lemma('nat_mod_eq_iff_eq_of_div_eq',[m,a,b],[dg],iff(M(m,a,b),eq(a,b)),
  both(intro(apply('nat_ext_div_mod_eq',[m,a,b])),intro(sameMod(m,a,b,'hyp'))))

lemma('mul_quotient_of_dvd',[m,a,x],[dvd(m,a),Q(a,m,x)],eq(mul(m,x),a),
  factor(m,a,k,cases(eq(mul(m,x),a),eq(m,0),
    via(mul(0,x),congr(t,mul(t,x),m,0),mul(0,k),'ring',mul(m,k),congr(t,mul(t,k),0,m,sym()),'hyp'),
    via(mul(m,k),congr(t,mul(m,t),x,k,apply('quotient_unique',[a,m,x,k],['hyp',
      apply('division_quotient',[a,m,k,0],[both(pos(m),via(mul(m,k),'ring','hyp'))])])),'hyp'))))
const divided=every([x,y,z],impl(Q(m,d,x),Q(a,d,y),Q(b,d,z),M(x,y,z)))
const triple=invoke([u,w,g],[Q(m,d,u),Q(a,d,w),Q(b,d,g)],M(u,w,g),[x,y,z])
const undo=(a,x)=>apply('mul_quotient_of_dvd',[d,a,x])
const raised=apply('nat_mod_eq_mul_left_prime',[x,y,z,d],[triple])
lemma('nat_mod_eq_of_div',[m,a,b,d],[divided,dvd(d,a),dvd(d,b),dvd(d,m)],M(m,a,b),
  readQ(m,d,x,readQ(a,d,y,readQ(b,d,z,change(t=>M(t,a,b),mul(d,x),m,undo(m,x),
    changeM(mul(d,x),a,b,mul(d,y),mul(d,z),raised,undo(a,y),undo(b,z)))))))
