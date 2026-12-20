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
import {la,lb,outL,useL,sameL,readGap,writeGap} from './lcm.mjs'

const [a,b,c,d,e,g,h,i,k,l,m,n,p,q,r,u,w,x,y,z,t]=vars(
  'a b c d e gcd h i k lcm m n leftPart quotient r u w x y z temporary')

// If a divides b*c, taking gcd with a on either factor preserves
// divisibility by a. When b and c are coprime, so are the two gcds.
const bc=mul(b,c),xy=mul(x,y),gx=G(a,b,x),gy=G(a,c,y)
const itsProduct=every([x,y],impl(gx,gy,eq(xy,a)))
const xyCoprime=apply('nat_coprime_of_dvd',[x,b,y,c],[gb(a,b,x),gb(a,c,y)])
const dividesA=outL(x,y,xy,a,ga(a,b,x),ga(a,c,y),
  apply('lcm_of_coprime',[x,y],[xyCoprime]))
const byGcd=intoScaled(a,b,x,c,a,factorRight(c,a),
  change(t=>dvd(a,t),bc,mul(c,b),'ring','hyp'))
const aDivides=intoScaled(a,c,y,x,a,factorRight(x,a),
  change(t=>dvd(a,t),mul(c,x),mul(x,c),'ring',byGcd))
const readBoth=invoke([u,w],[G(a,b,u),G(a,c,w)],eq(mul(u,w),a),[x,y])
const dividesBC=dividesThrough(xy,mul(x,c),bc,
  scaleDvd(x,y,c,gb(a,c,y)),factor(x,b,k,witness(k,via(mul(mul(x,k),c),'ring',
    congr(t,mul(t,c),mul(x,k),b))),gb(a,b,x)))
lemma('nat_gcd_mul_gcd_eq_iff_dvd_mul_of_coprime',[a,b,c],[C(b,c)],iff(itsProduct,dvd(a,bc)),
  both(intro(useG(a,b,x,useG(a,c,y,change(t=>dvd(t,bc),xy,a,readBoth,dividesBC)))),
    intro(gens([x,y],intros(2,sameDivisors(xy,a,dividesA,aDivides))))))

// Complementary divisors reverse divisibility. Their least common
// multiple is the quotient by the greatest common divisor.
const relation=[Q(c,b,x),Q(c,a,y),L(x,y,l),G(b,a,g),Q(c,g,q)]
const gDvdC=dividesThrough(g,b,c,ga(b,a,g))
const exact=(m,k,d)=>apply('mul_quotient_of_dvd',[m,c,k],[d])
const toDiv=(m,k,h)=>invoke([u,w],[Q(c,m,u),Q(c,g,w)],dvd(u,w),[k,q],[],
  apply('nat_div_dvd_div_left',[g,m,c],['hyp',h]))
const lDvd=outL(x,y,l,q,toDiv(b,x,ga(b,a,g)),toDiv(a,y,gb(b,a,g)))
const timesL=(m,k,d)=>change(t=>dvd(t,mul(l,m)),mul(m,k),c,exact(m,k),
  factor(k,l,i,witness(i,via(mul(mul(k,i),m),'ring',congr(t,mul(t,m),mul(k,i),l))),d))
const cDvd=intoScaled(b,a,g,l,c,timesL(b,x,la(x,y,l)),timesL(a,y,lb(x,y,l)))
const positive=unscaleDvd(g,q,l,change(t=>dvd(t,mul(g,l)),c,mul(g,q),sym(exact(g,q,gDvdC)),
  change(t=>dvd(c,t),mul(l,g),mul(g,l),'ring',cDvd)))
const zeroB=apply('dvd_zero_left',[b],[change(t=>dvd(t,b),g,0,'hyp',ga(b,a,g))])
const zeroQ=(m,k,d)=>apply('quotient_zero_divisor',[c,k],[change(t=>Q(c,t,k),m,0,d,'hyp')])
const ifZero=change(t=>dvd(t,l),x,q,via(0,zeroQ(b,x,zeroB),sym(zeroQ(g,q,'hyp'))),la(x,y,l))
lemma('nat_div_lcm_eq_div_gcd',[a,b,c],[dvd(b,c),dvd(a,c)],
  every([x,y,l,g,q],impl(...relation,eq(l,q))),
  gens([x,y,l,g,q],intros(5,sameDivisors(l,q,lDvd,cases(dvd(q,l),eq(g,0),ifZero,positive)))))
