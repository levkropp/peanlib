import {vars,mul,eq,neg,impl,all,every,gens,intro,intros,mp,ap,via,sym,rw,lemma,apply,use,
  have,invoke,cases} from './calculus.mjs'
import {change} from './order.mjs'
import {gcd as G,totient as T} from './graphs.mjs'
import {divides as dvd,either,prime as Pr} from './sequence.mjs'
import {factor} from './divisibility.mjs'
import {ga,gb,intoG,sameG,useG,dividesThrough} from './euclid.mjs'
import {mulDivides,dividesMul,factorLeft,intoScaled,unscaleDvd} from './scaling.mjs'
import {nonunitDvd} from './prime.mjs'
import {withTotient,sameTotient} from './counting.mjs'
import {setInput} from './totient.mjs'
import {timesT} from './totient-period.mjs'
import {primeStep} from './totient-prime.mjs'
import {primPred,byPrimeFactor} from './totient-product.mjs'

const [p,d,a,b,g,h,k,q,r,z,u,w,x,y,t,j,m1,m2,m3,m4,m5,m6]=
  vars('prime cofactor a b oldGcd newGcd quotient old oldProduct product oldCommon common left right pred other b0 g0 u0 r0 q0 y0')

// g divides h, which in turn divides p*g. Cancel the common
// divisor before using primality. The g=0 case needs no cancellation.
const pd=mul(p,d),pg=mul(p,g)
const gh=intoG(pd,b,h,g,dividesMul(g,p,d,ga(d,b,g)),gb(d,b,g))
const upper=intoScaled(d,b,g,p,h,ga(pd,b,h),dividesMul(h,p,b,gb(pd,b,h)))
const quotientDvd=unscaleDvd(g,k,p,change(i=>dvd(mul(g,k),i),pg,mul(g,p),'ring',
  change(i=>dvd(i,pg),h,mul(g,k),sym(),upper)))
const quotientPrime=nonunitDvd(p,k,'hyp',quotientDvd,
  intro(mp(eq(h,g),'hyp',via(mul(g,k),sym(),rw(k,1,'hyp')))))
const nonzeroG=intro(mp(eq(h,g),'hyp',via(0,apply('dvd_zero_left',[h],
  [change(i=>dvd(i,h),g,0,'hyp',gh)]),sym())))
lemma('gcd_after_prime',[p,d,b,g,h],[Pr(p),G(d,b,g),G(pd,b,h)],either(eq(h,g),eq(h,pg)),
  intro(have(neg(eq(g,0)),nonzeroG,factor(g,h,k,via(mul(g,k),sym(),rw(k,p,quotientPrime)),gh))))

// The invariant retains one output variable for each count. The
// translated Mathlib statement repeats gcd(a,b); uniqueness relates
// the two occurrences in the final step.
const result=(w,z,x,y,h)=>eq(mul(w,z),mul(mul(x,y),h))
const assumptions=(a,b,h,w,z,x,y)=>[G(a,b,h),T(h,w),T(mul(a,b),z),T(a,x),T(b,y)]
const identityAt=a=>every([b,h,w,z,x,y],impl(...assumptions(a,b,h,w,z,x,y),result(w,z,x,y,h)))
const close=body=>gens([b,h,w,z,x,y],intros(5,body))
const zZero=apply('nat_totient_zero',[z],[setInput(mul(0,b),0,z,'ring')])
const base=close(via(0,rw(z,0,zZero),sym(rw(x,0,apply('nat_totient_zero',[x])))))
const hOne=apply('dvd_one',[h],[ga(1,b,h)])
const wOne=apply('nat_totient_one',[w],[setInput(h,1,w,hOne)])
const zSame=sameTotient(b,z,y,setInput(mul(1,b),b,z,'ring'))
const unit=close(via(y,rw(w,1,wOne,rw(z,y,zSame)),
  sym(rw(x,1,apply('nat_totient_one',[x]),rw(h,1,hOne)))))

const step=(p,d)=>{
  const pd=mul(p,d),pg=mul(p,g),db=mul(d,b),pdb=mul(p,db),goal=result(w,z,x,y,h)
  const previous=invoke([m1,m2,m3,m4,m5,m6],assumptions(d,m1,m2,m3,m4,m5,m6),
    result(m3,m4,m5,m6,m2),[b,g,u,r,q,y])
  const xIs=(f,atD)=>sameTotient(pd,x,mul(f,q),'hyp',atD)
  const zIs=(f,atDB)=>sameTotient(pdb,z,mul(f,r),setInput(mul(pd,b),pdb,z,'ring'),atDB)
  const repeated=timesT(p,d,q),fresh=primeStep(p,d,q,t,'hyp','hyp','hyp',sym())
  const twice=timesT(p,db,r,mulDivides(p,d,b))
  const lift=(factor,count,atW,coef,atZ,f,atD,newG)=>via(
    mul(factor,mul(u,r)),rw(w,count,atW,rw(z,mul(coef,r),zIs(coef,atZ))),
    mul(factor,mul(mul(q,y),g)),rw(mul(u,r),mul(mul(q,y),g),previous),
    sym(rw(x,mul(f,q),xIs(f,atD),rw(h,newG,'hyp'))))

  // If gcd is unchanged and p does not divide d, it cannot divide
  // b either. Both the count and the product use the same multiplier.
  const sameW=sameTotient(g,w,u,setInput(h,g,w,'hyp'))
  const noB=intro(mp(dvd(p,d),'hyp',dividesThrough(p,g,d,change(i=>dvd(p,i),h,g,'hyp',
    intoG(pd,b,h,p,factorLeft(p,d),'hyp')),ga(d,b,g))))
  const noDB=apply('nat_prime_not_dvd_mul',[p,d,b],['hyp','hyp',noB])
  const unchanged=cases(goal,dvd(p,d),
    lift(p,u,sameW,p,twice,p,repeated,g),
    primPred(p,t,lift(t,u,sameW,t,primeStep(p,db,r,t,'hyp',noDB,'hyp',sym()),t,fresh,g)))

  // Otherwise h=p*g. Then p divides b and is a divisor of g exactly
  // when it divides d. This accounts for the extra factor on each side.
  const larger=mp(neg(eq(h,g)),apply('gcd_after_prime',[p,d,b,g,h]))
  const dividesB=dividesThrough(p,h,b,change(i=>dvd(p,i),pg,h,sym(),factorLeft(p,g)),gb(pd,b,h))
  const atProduct=timesT(p,db,r,dividesMul(p,d,b,dividesB))
  const absent=intro(mp(dvd(p,d),'hyp',dividesThrough(p,g,d,'hyp',ga(d,b,g))))
  const multiplied=(f,atD,atG)=>lift(mul(f,p),mul(f,u),
    sameTotient(pg,w,mul(f,u),setInput(h,pg,w,'hyp'),atG),p,atProduct,f,atD,pg)
  const changed=have(eq(h,pg),larger,cases(goal,dvd(p,d),
    multiplied(p,repeated,timesT(p,g,u,intoG(d,b,g,p,'hyp',dividesB))),
    primPred(p,t,multiplied(t,fresh,primeStep(p,g,u,t,'hyp',absent,'hyp',sym())))))
  const computation=cases(goal,eq(h,g),unchanged,changed)
  return close(useG(d,b,g,withTotient(g,u,withTotient(db,r,withTotient(d,q,computation)))))
}
lemma('totient_gcd_product',[],[],all(a,identityAt(a)),byPrimeFactor(identityAt,base,unit,step))
const exact=ap(use('totient_gcd_product',a,b,h,w,z,x,y),...assumptions(a,b,h,w,z,x,y).map(f=>[f]))
lemma('nat_totient_gcd_mul_totient_mul',[a,b,h,w,z,x,y,j],[...assumptions(a,b,h,w,z,x,y),G(a,b,j)],
  result(w,z,x,y,j),change(i=>result(w,z,x,y,i),h,j,sameG(a,b,h,j),exact))
