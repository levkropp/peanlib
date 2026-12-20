import {vars,s,mul,eq,le,neg,impl,all,every,gen,gens,intro,intros,mp,ap,witness,via,sym,rw,
  lemma,apply,use,have,invoke,cases} from './calculus.mjs'
import {refl,fromEq,times,conflict,ne,ltLe,weaken,convert,change,notLt,timesLt} from './order.mjs'
import {even as E,totient as T} from './graphs.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {pos,factor} from './divisibility.mjs'
import {mulDivides} from './scaling.mjs'
import {evenDvd} from './even.mjs'
import {nonunitDvd,nonzero} from './prime.mjs'
import {divisorNZ} from './prime-factors.mjs'
import {withTotient,sameTotient} from './counting.mjs'
import {setInput,setTot,t0,tPos,tLe} from './totient.mjs'
import {timesT} from './totient-period.mjs'
import {primeStep} from './totient-prime.mjs'
import {primPred,byPrimeFactor} from './totient-product.mjs'

const [n,a,b,x,y,z,q,r,t,k,v1,v2,v3,v4]=vars('input a b value other total previous product pred factor b0 x0 y0 z0')

// At every prime-factor step the multiplier for the product is at
// least the multiplier for its first factor. The latter can only
// increase from p-1 to p when the new prime also divides b.
const lower=(a,b,x,y,z)=>impl(T(a,x),T(b,y),T(mul(a,b),z),le(mul(x,y),z))
const at=a=>every([b,x,y,z],lower(a,b,x,y,z))
const begin=m=>gens([b,x,y,z],intros(3,fromEq(mul(x,y),z,via(m?y:0,
  rw(x,m,apply(m?'nat_totient_one':'nat_totient_zero',[x])),
  sameTotient(m?b:0,m?y:0,z,m?'hyp':t0,setInput(mul(m,b),m?b:0,z,'ring'))))))
const step=(p,d)=>{
  const pd=mul(p,d),db=mul(d,b),pdb=mul(p,db)
  const before=invoke([v1,v2,v3,v4],[T(d,v2),T(v1,v3),T(mul(d,v1),v4)],
    le(mul(v2,v3),v4),[b,q,y,r])
  const branch=(u,w,atD,atDB,next)=>convert(mul(x,y),z,mul(u,mul(q,y)),mul(w,r),
    times(u,w,mul(q,y),r,next,before),rw(x,mul(u,q),sameTotient(pd,x,mul(u,q),'hyp',atD)),
    sameTotient(pdb,mul(w,r),z,atDB,setInput(mul(pd,b),pdb,z,'ring')))
  const goal=le(mul(x,y),z)
  const repeated=branch(p,p,timesT(p,d,q),timesT(p,db,r,mulDivides(p,d,b)),refl(p))
  const fresh=primeStep(p,d,q,t,'hyp','hyp','hyp',sym())
  const single=primPred(p,t,cases(goal,dvd(p,db),
    branch(t,p,fresh,timesT(p,db,r),weaken(t,p,fromEq(s(t),p,sym()))),
    branch(t,t,fresh,primeStep(p,db,r,t,'hyp','hyp','hyp',sym()),refl(t))))
  return gens([b,x,y,z],intros(3,withTotient(d,q,withTotient(db,r,cases(goal,dvd(p,d),repeated,single)))))
}
lemma('nat_totient_super_multiplicative',[],[],all(n,at(n)),byPrimeFactor(at,begin(0),begin(1),step))
export const superT=(a,b,x,y,z,p,h,f)=>ap(use('nat_totient_super_multiplicative',a,b,x,y,z),
  [T(a,x),p],[T(b,y),h],[T(mul(a,b),z),f])

// Equality at a strict multiple forces its quotient to have count
// at most one. It cannot be 0 or 1, so it must be 2.
const same=(a,b)=>every([v1,v2],impl(T(a,v1),T(b,v2),eq(v1,v2)))
const pairValue=(a,b,x,y,h,e,f)=>invoke([v1,v2],[T(a,v1),T(b,v2)],eq(v1,v2),[x,y],[h,e],f)
const equalCount=(a,b,x)=>withTotient(b,z,setTot(b,z,x,sym(pairValue(a,b,x,z))))
const posInput=intro(mp(eq(a,b),'hyp',via(0,'hyp',
  sym(apply('dvd_zero_left',[b],[change(t=>dvd(t,b),a,0,'hyp','hyp')])))))
const positive=tPos(a,x,pos(a,posInput))
const bPos=ltLe(0,x,b,positive,tLe(b,x))
const kPos=pos(k,divisorNZ(k,b,witness(a,via(mul(a,k),'ring','hyp')),nonzero(b,bPos)))
const kNotUnit=intro(mp(eq(a,b),'hyp',via(mul(a,k),sym(rw(k,1,'hyp')),'hyp')))
const low=superT(a,k,x,y,x,'hyp','hyp',setInput(b,mul(a,k),x,sym()))
const strictGrowth=convert(s(x),mul(x,y),s(mul(1,x)),mul(y,x),timesLt(1,y,x,x,'hyp',positive,refl(x)))
const atMost=gen(y,intro(notLt(1,y,intro(conflict(x,mul(x,y),strictGrowth,low)))))
const quotient=nonunitDvd(2,k,use('nat_prime_two'),
  apply('nat_dvd_two_of_totient_le_one',[k],[kPos,atMost]),kNotUnit)
const equalOrDouble=either(eq(a,b),eq(mul(2,a),b))
lemma('nat_eq_or_eq_of_totient_eq_totient',[a,b],[dvd(a,b),same(a,b)],equalOrDouble,
  intro(withTotient(a,x,have(T(b,x),equalCount(a,b,x),
    factor(a,b,k,via(mul(a,k),sym(rw(k,2,quotient)),'hyp'))))))

// In the doubling case evenness doubles the count as well. A positive
// count cannot equal its double.
const double=mp(neg(eq(a,b)),apply('nat_eq_or_eq_of_totient_eq_totient',[a,b]))
const timesTwo=setInput(mul(2,a),b,mul(2,x),double,timesT(2,a,x,evenDvd(a)))
const twice=pairValue(a,b,x,mul(2,x),'hyp',timesTwo)
const grows=convert(s(x),mul(2,x),s(mul(1,x)),mul(2,x),timesLt(1,2,x,x,refl(2),positive,refl(x)))
lemma('even_eq_of_totient_eq_totient',[a,b],[dvd(a,b),E(a),same(a,b)],eq(a,b),
  ['dne',intro(withTotient(a,x,mp(eq(x,mul(2,x)),ne(x,mul(2,x),grows),twice)))])
