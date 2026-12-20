import {vars,v,s,add,mul,eq,lt,neg,impl,all,every,gens,intro,intros,mp,ap,both,obtain,
  witness,via,sym,rw,lemma,apply,use,have,invoke,cases} from './calculus.mjs'
import {refl,fromEq,trans,plus,times,prev,succLe,conflict,ne,convert,change,timesLt} from './order.mjs'
import {coprime as C,sub,totient as T} from './graphs.mjs'
import {divides as dvd,prime as Pr} from './sequence.mjs'
import {pos,iff,byEq,factor} from './divisibility.mjs'
import {subEq} from './truncated.mjs'
import {readSub} from './log-division.mjs'
import {dvdZero} from './euclid.mjs'
import {mulDivides,dividesMul} from './scaling.mjs'
import {bound,nonzero,primeNz,primeNotDvd} from './prime.mjs'
import {withDivisor,nz2,divisorNZ,atLeastTwo} from './prime-factors.mjs'
import {strongInduction,withPrime} from './prime-divisors.mjs'
import {withTotient,sameTotient} from './counting.mjs'
import {atTot,setInput,setTot,t0,tPos} from './totient.mjs'
import {cLeft,cRight,timesT} from './totient-period.mjs'
import {primeStep} from './totient-prime.mjs'

const [n,p,d,k,b,a,x,y,z,r,t,v1,v2]=vars('number prime quotient k b a value other total pred term first second')
export const adjustT=(n,x,m,y,p,h='ring',e='ring')=>setInput(n,m,y,h,setTot(n,x,y,e,p))
export const primPred=(p,r,body,h)=>obtain(r,eq(p,s(r)),prev(p,primeNz(p,h)),body)
export const tLt=(n,x,h,p)=>atTot(n,t=>lt(t,n),x,p,apply('nat_totient_lt',[n],[h]))
export const phiBound=(a,b,x,y,p,q)=>apply('totient_mul_le',[a,b,x,y],[p,q])

// Composite n = d*k loses at least d positions when each block misses
// a position. Thus a totient equal to n-1 forces primality.
const e=mul(d,k),dt=mul(d,z)
const kNonzero=divisorNZ(k,n,witness(d,via(e,'ring','hyp')),nz2(n))
const kNonunit=intro(mp(eq(d,n),ne(d,n),via(e,sym(rw(k,1,'hyp')),'hyp')))
const short=tLt(k,z,atLeastTwo(k,kNonzero,kNonunit))
const double=plus(x,dt,2,d,phiBound(d,k,z,x,'hyp',setInput(n,e,x,sym())),'hyp')
const more=convert(s(s(x)),mul(d,s(z)),add(x,2),add(dt,d),double)
const impossible=conflict(s(x),n,
  trans(s(s(x)),mul(d,s(z)),n,more,convert(mul(d,s(z)),n,mul(d,s(z)),e,
    times(d,d,s(z),k,refl(d),short),'ring','hyp')),fromEq(n,s(x),sym()))
const below=change(t=>lt(1,t),s(x),n,'hyp',succLe(1,x,tPos(n,x)))
lemma('prime_of_totient_succ',[n,x],[lt(0,n),T(n,x),eq(s(x),n)],Pr(n),
  ['dne',intro(have(lt(1,n),below,withDivisor(n,d,factor(d,n,k,withTotient(k,z,impossible)))))])
const equality=every([x,r],impl(T(n,x),sub(n,1,r),eq(x,r)))
const identify=invoke([v1,v2],[T(n,v1),sub(n,1,v2)],eq(v1,v2),[x,r])
const oneOff=via(s(r),['congrS',identify],add(1,r),'ring',subEq(n,1,r))
lemma('nat_totient_eq_iff_prime',[n],[lt(0,n)],iff(equality,Pr(n)),both(
  intro(withTotient(n,x,readSub(n,1,r,apply('prime_of_totient_succ',[n,x],['hyp','hyp',oneOff])))),
  intro(apply('nat_totient_prime',[n]))))

// Induction by adding a prime factor. The nonzero premise excludes
// the only product for which a factor might not be strictly smaller.
lemma('prime_quotient_lt',[p,d],[Pr(p),neg(eq(d,0))],lt(d,mul(p,d)),
  convert(s(d),mul(p,d),s(mul(1,d)),mul(p,d),timesLt(1,p,d,d,bound(p),pos(d),refl(d))))
export function byPrimeFactor(P,base,unit,step){
  const [f,u]=vars('newFactor oldFactor')
  return strongInduction(P,(m,ih)=>{
    const nonzero=divisorNZ(u,m,witness(f,via(mul(f,u),'ring','hyp')))
    const smaller=change(t=>lt(u,t),mul(f,u),m,'hyp',apply('prime_quotient_lt',[f,u]))
    const atStep=have(neg(eq(u,0)),nonzero,have(P(u),ih(u,smaller),
      change(P,mul(f,u),m,'hyp',step(f,u))))
    return cases(P(m),eq(m,0),change(P,0,m,sym(),base),
      cases(P(m),eq(m,1),change(P,1,m,sym(),unit),withPrime(m,f,factor(f,m,u,atStep))))
  })
}

// Build the count at (p*d)*b from the one at d*b. Coprimality of
// p and b makes the same multiplier apply to d and to d*b.
const productAt=m=>every([b,x,y],impl(C(m,b),T(m,x),T(b,y),T(mul(m,b),mul(x,y))))
const boundary=(m,h)=>gens([b,x,y],intros(3,adjustT(m?b:0,m?y:0,mul(m,b),mul(x,y),m?'hyp':t0,'ring',
  sym(rw(x,m,apply(h,[x]))))))
const step=(p,d)=>{
  const pd=mul(p,d),db=mul(d,b),pdb=mul(p,db)
  const previous=invoke([a,v1,v2],[C(d,a),T(d,v1),T(a,v2)],T(mul(d,a),mul(v1,v2)),
    [b,z,y],[cRight(p,d,b)])
  const eitherBranch=(f,atD,atDB)=>{
    const eqX=sameTotient(pd,x,mul(f,z),'hyp',atD)
    return adjustT(pdb,mul(f,mul(z,y)),mul(pd,b),mul(x,y),atDB,'ring',sym(rw(x,mul(f,z),eqX)))
  }
  const repeated=eitherBranch(p,timesT(p,d,z),
    timesT(p,db,mul(z,y),mulDivides(p,d,b),previous))
  const excluded=apply('nat_prime_not_dvd_mul',[p,d,b],['hyp','hyp',primeNotDvd(p,b,'hyp',cLeft(p,d,b))])
  const fresh=primPred(p,r,eitherBranch(r,primeStep(p,d,z,r,'hyp','hyp','hyp',sym()),
    primeStep(p,db,mul(z,y),r,'hyp',excluded,previous,sym())))
  return gens([b,x,y],intros(3,withTotient(d,z,cases(T(mul(pd,b),mul(x,y)),dvd(p,d),repeated,fresh))))
}
lemma('totient_product',[],[],all(n,productAt(n)),byPrimeFactor(productAt,
  boundary(0,'nat_totient_zero'),boundary(1,'nat_totient_one'),step))
export const productT=(a,b,x,y,h,g,f)=>ap(use('totient_product',a,b,x,y),
  [C(a,b),h],[T(a,x),g],[T(b,y),f])
lemma('nat_totient_mul',[a,b],[C(a,b)],every([z,x,y],impl(T(mul(a,b),z),T(a,x),T(b,y),eq(z,mul(x,y)))),
  gens([z,x,y],intros(3,sameTotient(mul(a,b),z,mul(x,y),'hyp',productT(a,b,x,y)))))

// Passing from n to any multiple factors the totient by either the
// prime itself or its predecessor at each step.
const dividesAt=m=>every([a,x,y],impl(T(a,x),T(mul(m,a),y),dvd(x,y)))
const noFactor=gens([a,x,y],intros(2,change(t=>dvd(x,t),0,y,
  sym(apply('nat_totient_zero',[y],[setInput(mul(0,a),0,y,'ring')])),dvdZero(x))))
const unitFactor=gens([a,x,y],intros(2,byEq(x,y,sameTotient(a,x,y,'hyp',setInput(mul(1,a),a,y,'ring')))))
const timesFactor=(p,d)=>{
  const da=mul(d,a),pda=mul(p,da),expanded=mul(mul(p,d),a)
  const smaller=invoke([b,v1,v2],[T(b,v1),T(mul(d,b),v2)],dvd(v1,v2),[a,x,z])
  const end=(m,h)=>change(t=>dvd(x,t),mul(m,z),y,
    sameTotient(pda,mul(m,z),y,h,setInput(expanded,pda,y,'ring')),dividesMul(x,m,z,smaller))
  return gens([a,x,y],intros(2,withTotient(da,z,cases(dvd(x,y),dvd(p,da),
    end(p,timesT(p,da,z)),primPred(p,r,end(r,primeStep(p,da,z,r,'hyp','hyp','hyp',sym())))))))
}
lemma('totient_multiple',[],[],all(n,dividesAt(n)),byPrimeFactor(dividesAt,noFactor,unitFactor,timesFactor))
const inProduct=ap(use('totient_multiple',k,a,x,y),[T(a,x)],[T(mul(k,a),y),
  setInput(b,mul(k,a),y,via(mul(a,k),sym(),'ring'))])
lemma('nat_totient_dvd_of_dvd',[a,b],[dvd(a,b)],every([x,y],impl(T(a,x),T(b,y),dvd(x,y))),
  gens([x,y],intros(2,factor(a,b,k,inProduct))))
export const dvdT=(a,b,x,y,h,p,q)=>{
  const [u,v]=vars('first second')
  return invoke([u,v],[T(a,u),T(b,v)],dvd(u,v),[x,y],[p,q],apply('nat_totient_dvd_of_dvd',[a,b],[h]))
}
