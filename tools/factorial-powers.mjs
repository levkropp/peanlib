import {vars,s,add,mul,eq,lt,le,neg,imp,impl,all,every,gen,gens,intro,intros,ap,obtain,
  witness,via,sym,rw,lemma,apply,use,invoke,induct,cases} from './calculus.mjs'
import {refl,zero,fromEq,plus,times,opposite,ltLe,leLt,weaken,convert,change,unsucc,plusLt,
  timesLt,posSucc,posPred} from './order.mjs'
import {factorial as F,ascFactorial as A,descFactorial as Dn,power as P} from './graphs.mjs'
import {pos} from './divisibility.mjs'
import {readPower,readFact} from './recursion.mjs'
import {subEq,subZero} from './truncated.mjs'
import {readSub,inc} from './log-division.mjs'
import {zeroFact,nextFact} from './fact.mjs'
import {readAsc,readDesc} from './ordered-selections.mjs'
import {zeroPower,nextPower,setPower} from './power.mjs'
import {powPos} from './fact.mjs'
import {atD,stepD} from './descending.mjs'
import {setA,atA,fromA,stepA} from './ascending.mjs'

const [n,k,x,z,p,q,r,t,f,w,a,b,c]=vars('input size product next value newPower difference pred orders large a b c')
const sum=add(n,k),sn=inc(n),ik=inc(k)

// Bound a product by comparing each successive factor. The upper
// bound for a descending run also handles a zero in the product.
const lower=k=>every([q,z],impl(P(n,k,q),A(n,k,z),le(q,z)))
const lowBefore=invoke([a,b],[P(n,k,a),A(n,k,b)],le(a,b),[p,x])
const initial=via(1,zeroPower(n,q),sym(apply('nat_asc_factorial_zero',[n,z])))
const lo=times(n,sum,p,x,witness(k),lowBefore)
const pNext=via(mul(p,n),nextPower(n,k,p,q),'ring')
const endLow=convert(q,z,mul(n,p),mul(sum,x),lo,pNext,sym(stepA(n,k,z,x)))
const liftLow=readPower(n,k,p,readAsc(n,k,x,endLow))
lemma('nat_pow_succ_le_asc_factorial',[n],[],all(k,lower(k)),induct(k,
  gens([q,z],intros(2,fromEq(q,z,initial))),gens([q,z],intros(2,liftLow))))
export const lowA=(n,k,p,x,h,e)=>ap(use('nat_pow_succ_le_asc_factorial',n,k,p,x),
  [P(n,k,p),h],[A(n,k,x),e])

const upper=k=>every([z,q],impl(Dn(n,k,z),P(n,k,q),le(z,q)))
const highBefore=invoke([a,b],[Dn(n,k,a),P(n,k,b)],le(a,b),[x,p])
const first=via(1,apply('nat_desc_factorial_zero',[n,z]),sym(zeroPower(n,q)))
const prodD=stepD(n,k,z,r,x,atD(n,s(k),ik,z,'ring'))
const hi=times(r,n,x,p,apply('sub_le',[n,k,r]),highBefore)
const endHigh=convert(z,q,mul(r,x),mul(n,p),hi,prodD,sym(pNext))
const liftHigh=readPower(n,k,p,readDesc(n,k,x,readSub(n,k,r,endHigh)))
lemma('nat_desc_factorial_le_pow',[n],[],all(k,upper(k)),induct(k,
  gens([z,q],intros(2,fromEq(z,q,first))),gens([z,q],intros(2,liftHigh))))
export const highD=(n,k,x,p,h,e)=>ap(use('nat_desc_factorial_le_pow',n,k,x,p),
  [Dn(n,k,x),h],[P(n,k,p),e])
lemma('nat_asc_factorial_le_pow_add',[n,k,z,q],[A(sn,k,z),P(sum,k,q)],le(z,q),
  highD(sum,k,z,q,fromA(sn,k,z,sum)))

// A length of at least two forces a strict comparison at the last
// factor. On the descending side compare to the positive power,
// so no positivity assumption on the shortened product is needed.
const positive=powPos(n,k,p)
const longer=convert(s(n),sum,s(add(0,n)),add(k,n),plusLt(0,k,n,n,'hyp',refl(n)))
const greater=timesLt(n,sum,p,x,longer,positive,lowA(n,k,p,x))
const strictlyAbove=convert(s(q),z,s(mul(n,p)),mul(sum,x),greater,['congrS',pNext],sym(stepA(n,k,z,x)))
lemma('asc_factorial_strict_step',[n,k,q,z],[lt(0,n),lt(0,k),P(n,s(k),q),A(n,s(k),z)],lt(q,z),
  readPower(n,k,p,readAsc(n,k,x,strictlyAbove)))

const keep=convert(s(r),n,s(add(0,r)),add(k,r),plusLt(0,k,r,r,'hyp',refl(r)),'ring',subEq(n,k,r))
const shorter=cases(lt(r,n),le(k,n),keep,
  change(i=>lt(i,n),0,r,sym(subZero(n,k,r,opposite(k,n))),'hyp'))
const positiveGap=timesLt(r,n,p,p,shorter,positive,refl(p))
const upperGap=leLt(mul(r,x),mul(r,p),mul(n,p),times(r,r,x,p,refl(r),highD(n,k,x,p)),positiveGap)
const strictlyBelow=convert(s(z),q,s(mul(r,x)),mul(n,p),upperGap,['congrS',prodD],sym(pNext))
lemma('desc_factorial_strict_step',[n,k,z,q],[lt(0,n),lt(0,k),Dn(n,s(k),z),P(n,s(k),q)],lt(z,q),
  readPower(n,k,p,readDesc(n,k,x,readSub(n,k,r,strictlyBelow))))
const prevSize=unsucc(1,t,change(i=>le(2,i),k,s(t),'hyp','hyp'))
const predOfSize=posPred(k,weaken(1,k))
lemma('asc_factorial_strict',[n,k,q,z],[lt(0,n),le(2,k),P(n,k,q),A(n,k,z)],lt(q,z),
  obtain(t,eq(k,s(t)),predOfSize,apply('asc_factorial_strict_step',[n,t,q,z],
    ['hyp',prevSize,setPower(n,k,s(t),q,'hyp'),atA(n,k,s(t),z,'hyp')])))
lemma('desc_factorial_strict',[n,k,z,q],[lt(0,n),le(2,k),Dn(n,k,z),P(n,k,q)],lt(z,q),
  obtain(t,eq(k,s(t)),predOfSize,apply('desc_factorial_strict_step',[n,t,z,q],
    ['hyp',prevSize,atD(n,k,s(t),z,'hyp'),setPower(n,k,s(t),q,'hyp')])))
export const strictA=(n,k,q,z,h,e,d,p)=>apply('asc_factorial_strict',[n,k,q,z],[h,e,d,p])
export const strictD=(n,k,z,q,h,e,d,p)=>apply('desc_factorial_strict',[n,k,z,q],[h,e,d,p])

const posSn=convert(1,sn,1,s(n),posSucc(n))
const two=add(k,2)
lemma('nat_pow_lt_asc_factorial_prime',[n,k,q,z],[P(sn,two,q),A(sn,two,z)],lt(q,z),
  strictA(sn,two,q,z,posSn,witness(k)))
const under=d=>gens([q,z],intros(2,d))
lemma('nat_pow_lt_asc_factorial',[n,k],[le(2,k)],every([q,z],impl(P(sn,k,q),A(sn,k,z),lt(q,z))),
  under(strictA(sn,k,q,z,posSn)))
lemma('nat_asc_factorial_lt_pow_add',[n,k],[le(2,k)],every([z,q],impl(A(sn,k,z),P(sum,k,q),lt(z,q))),
  gens([z,q],intros(2,strictD(sum,k,z,q,ltLe(0,k,sum,weaken(1,k),witness(n)),
    'hyp',fromA(sn,k,z,sum)))))
lemma('nat_desc_factorial_lt_pow',[n],[neg(eq(n,0))],
  all(k,imp(le(2,k),every([z,q],impl(Dn(n,k,z),P(n,k,q),lt(z,q))))),
  gen(k,intro(gens([z,q],intros(2,strictD(n,k,z,q,pos(n)))))))

// At a positive base n the next factor n+k is bounded by n*(k+1).
// Starting from 1 this gives the factorial-weighted power estimate.
const big=(w,q)=>mul(w,q)
const boundAt=k=>every([z,w,q],impl(A(n,k,z),F(k,w),P(n,k,q),le(z,big(w,q))))
const start=fromEq(z,big(w,q),via(1,apply('nat_asc_factorial_zero',[n,z]),
  sym(rw(w,1,zeroFact(w),rw(q,1,zeroPower(n,q))))))
const before=invoke([a,b,c],[A(n,k,a),F(k,b),P(n,k,c)],le(a,big(b,c)),[x,f,p])
const room=convert(sum,mul(n,s(k)),add(n,mul(1,k)),add(n,mul(n,k)),
  plus(n,n,mul(1,k),mul(n,k),refl(n),times(1,n,k,k,pos(n),refl(k))))
const boundStep=times(sum,mul(n,s(k)),x,big(f,p),room,before)
const enough=convert(z,big(w,q),mul(sum,x),mul(mul(n,s(k)),big(f,p)),boundStep,
  stepA(n,k,z,x),sym(rw(w,mul(s(k),f),nextFact(k,f,w),rw(q,mul(p,n),nextPower(n,k,p,q)))))
const trivial=change(i=>le(i,big(w,q)),0,z,
  sym(apply('nat_zero_asc_factorial',[k,z],[setA(n,0,s(k),z,'hyp')])),zero(big(w,q)))
const up=cases(le(z,big(w,q)),eq(n,0),trivial,readAsc(n,k,x,readFact(k,f,readPower(n,k,p,enough))))
const prove=h=>gens([z,w,q],intros(3,h))
lemma('nat_asc_factorial_le_factorial_mul_pow',[n],[],all(k,boundAt(k)),induct(k,prove(start),prove(up)))
