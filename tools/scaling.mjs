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

const [a,b,c,d,g,h,k,x,y,q,w,j,t,m,n]=vars('a b c divisor gcd secondGcd multiplier x y quotient w j temporary m n')
export const mulDivides=(d,a,b,p)=>apply('rp_dvd_mul',[d,a,b],[p])
export const dividesMul=(d,k,a,p)=>change(t=>dvd(d,t),mul(a,k),mul(k,a),'ring',mulDivides(d,a,k,p))
export const factorLeft=(a,b)=>witness(b,'rfl')
export const factorRight=(a,b)=>witness(a)
const ka=mul(k,a),kb=mul(k,b),kg=mul(k,g),kx=mul(k,x)
lemma('mul_dvd_mul_left',[k,a,b],[dvd(a,b)],dvd(ka,kb),
  factor(a,b,x,witness(x,via(mul(k,mul(a,x)),'ring',congr(t,mul(k,t),mul(a,x),b)))))
lemma('mul_dvd_mul_cancel_left',[k,a,b],[neg(eq(k,0)),dvd(ka,kb)],dvd(a,b),
  factor(ka,kb,x,witness(x,mulCancel(mul(a,x),b,k,via(mul(ka,x),'ring',kb,'hyp','ring')))))
export const scaleDvd=(k,a,b,d)=>apply('mul_dvd_mul_left',[k,a,b],[d])
export const unscaleDvd=(k,a,b,d,p)=>apply('mul_dvd_mul_cancel_left',[k,a,b],[p,d])
export const gcdOne=(a,b,p)=>pack(use('one_divides',a),use('one_divides',b),
  gen(d,intros(2,apply('dvd_of_eq',[d,1],[commonOne(a,b,d,'hyp','hyp',p)]))))

// A common divisor of scaled inputs divides the scaled gcd. In the
// positive case the gcd of the products is itself a multiple of k.
const kZero=change(t=>dvd(d,t),0,kg,sym(rw(k,0,'hyp')),dvdZero(d))
const kInH=intoG(ka,kb,h,k,factorLeft(k,a),factorLeft(k,b))
const drop=(u,e)=>unscaleDvd(k,x,u,change(t=>dvd(t,mul(k,u)),h,kx,sym(),e))
const smaller=intoG(a,b,g,x,drop(a,ga(ka,kb,h)),drop(b,gb(ka,kb,h)))
const scaled=change(t=>dvd(t,kg),kx,h,'hyp',scaleDvd(k,x,g,smaller))
const positive=useG(ka,kb,h,factor(k,h,x,
  dividesThrough(d,h,kg,intoG(ka,kb,h,d),scaled),kInH))
lemma('dvd_scaled_gcd',[a,b,g,k,d],[G(a,b,g),dvd(d,ka),dvd(d,kb)],dvd(d,kg),
  cases(dvd(d,kg),eq(k,0),kZero,positive))
export const intoScaled=(a,b,g,k,d,u,w,p)=>apply('dvd_scaled_gcd',[a,b,g,k,d],[p,u,w])
lemma('gcd_scale',[a,b,g,k],[G(a,b,g)],G(ka,kb,kg),
  pack(scaleDvd(k,g,a,ga(a,b,g)),scaleDvd(k,g,b,gb(a,b,g)),
    gen(d,intros(2,intoScaled(a,b,g,k,d)))))
lemma('gcd_one_of_coprime',[a,b],[C(a,b)],G(a,b,1),gcdOne(a,b))

const product=mul(a,b)
const dropRight=change(t=>dvd(c,t),mul(a,1),a,'ring',intoScaled(c,b,1,a,c,
  factorRight(a,c),'hyp',apply('gcd_one_of_coprime',[c,b])))
lemma('nat_coprime_dvd_mul_right',[a,b,c],[C(c,b)],iff(dvd(c,product),dvd(c,a)),
  both(intro(dropRight),intro(mulDivides(c,a,b))))
export const cancelCoprime=(c,a,b,p,e)=>forward(dvd(c,mul(a,b)),dvd(c,a),
  apply('nat_coprime_dvd_mul_right',[a,b,c],[e]),p)
lemma('nat_coprime_dvd_mul_left',[a,b,c],[C(c,a)],iff(dvd(c,product),dvd(c,b)),
  both(intro(cancelCoprime(c,b,a,change(t=>dvd(c,t),product,mul(b,a),'ring','hyp'))),
    intro(dividesMul(c,a,b))))
// A divisor of c is coprime to a whenever c is. This recovers the
// whole gcd of a*b and c, including c = 0.
const rebuild=gen(d,intros(2,cancelCoprime(d,b,a,change(t=>dvd(d,t),product,mul(b,a),'ring','hyp'),
  apply('nat_coprime_of_dvd_left',[d,c,a],['hyp',flipC(a,c)]))))
lemma('nat_gcd_mul_of_coprime_of_dvd',[a,b,c],[C(a,c),dvd(b,c)],
  all(g,imp(G(product,c,g),eq(g,b))),
  gen(g,intro(sameG(product,c,g,b,'hyp',pack(factorRight(a,b),'hyp',rebuild)))))

// Exact quotients compose. Division by zero is treated by the graph,
// with no cancellation of a vanishing factor.
const exact=(a,b,q,p)=>apply('mul_quotient_of_dvd',[a,b,q],[p])
const part=mul(x,y)
const zx=change(t=>Q(b,t,y),a,0,'hyp','hyp')
const zz=change(t=>Q(c,t,w),a,0,'hyp','hyp')
const ifZero=via(mul(x,0),congr(t,mul(x,t),y,0,apply('quotient_zero_divisor',[b,y],[zx])),
  0,'ring',sym(apply('quotient_zero_divisor',[c,w],[zz])))
const composed=via(mul(mul(a,y),x),'ring',mul(b,x),
  congr(t,mul(t,x),mul(a,y),b,exact(a,b,y)),c,exact(b,c,x),
  mul(a,w),sym(exact(a,c,w,dividesThrough(a,b,c))),'ring')
const triple=[Q(c,b,x),Q(b,a,y),Q(c,a,w)]
lemma('nat_div_mul_div',[a,b,c],[dvd(b,c),dvd(a,b)],
  every([x,y,w],impl(...triple,eq(part,w))),
  gens([x,y,w],intros(3,cases(eq(part,w),eq(a,0),ifZero,mulCancel(part,w,a,composed)))))
const [l,f,z]=vars('left factor right')
const quotientProduct=invoke([l,f,z],[Q(c,b,l),Q(b,a,f),Q(c,a,z)],eq(mul(l,f),z),
  [x,y,w],[],apply('nat_div_mul_div',[a,b,c]))
lemma('nat_div_dvd_div_left',[a,b,c],[dvd(b,c),dvd(a,b)],
  every([x,w],impl(Q(c,b,x),Q(c,a,w),dvd(x,w))),
  gens([x,w],intros(2,readQ(b,a,y,witness(y,quotientProduct)))))

// If a and b are coprime, no positive combination c*a+d*b equals a*b.
const ca=mul(c,a),db=mul(d,b),combo=add(ca,db)
const combined=eq(combo,product)
const remove=apply('dvd_remove_left',[a,ca,db],[factorRight(c,a),
  change(t=>dvd(a,t),product,combo,sym(),factorLeft(a,b))])
const aDivD=cancelCoprime(a,d,b,remove)
const more=plusLt(0,ca,product,db,posMul(c,a,pos(c),pos(a)),times(a,d,b,b,dvdLE(a,d,aDivD),refl(b)))
const tooLarge=mp(eq(product,combo),ne(product,combo,change(t=>lt(t,combo),add(0,product),product,
  'ring',more)),sym())
const oneB=commonOne(a,b,b,change(t=>dvd(b,t),0,a,sym(),dvdZero(b)),selfDvd(b))
const whenZero=mp(eq(d,0),'hyp',via(add(mul(c,0),mul(d,1)),'ring',
  add(mul(c,0),db),congr(t,add(mul(c,0),mul(d,t)),1,b,sym(oneB)),
  combo,congr(t,add(mul(c,t),db),0,a,sym()),product,'hyp',rw(a,0,'hyp')))
lemma('nat_coprime_mul_add_mul_ne_mul',[a,b,c,d],[C(a,b),neg(eq(c,0)),neg(eq(d,0))],
  neg(combined),intro(cases('bot',eq(a,0),whenZero,tooLarge)))
