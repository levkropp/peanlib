import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {choose as C,factorial as F,sub,quotient as Q} from './graphs.mjs'
import {entry,divides as dvd,either} from './sequence.mjs'
import {readFact,sameFact} from './recursion.mjs'
import {pos,iff,addCan,addRightCan,factor,forward,reverse,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {mulCancel} from './mod-cancel.mjs'
import {dividesThrough,selfDvd} from './euclid.mjs'
import {mulDivides,dividesMul,factorLeft,factorRight} from './scaling.mjs'
import {zeroFact,nextFact,stepFact,peelFact,setFact,factValue,factPos,factNz} from './fact.mjs'
import {inc,readSub,readQ,zeroEq} from './log-division.mjs'

// A coefficient above the diagonal is zero. In the other region the
// graph specifies an exact product, including a witness r with k+r=n.
const [n,k,z,u,r,x,y,w,i,p,q,j,t]=vars(
  'row column value other difference numerator first second i p q j t')
export const balance=(x,y,w,z)=>eq(mul(mul(y,w),z),x)
const facts=(n,k,r,x,y,w)=>[eq(add(k,r),n),F(n,x),F(k,y),F(r,w)]
const data=(n,k,z,r,x,y,w)=>[...facts(n,k,r,x,y,w),balance(x,y,w,z)]
const account=(n,k,z)=>{
  const [r,x,y,w]=vars('gap numerator left right')
  return exists([r,x,y,w],conj(...data(n,k,z,r,x,y,w)))
}
lemma('choose_empty',[n,k],[lt(n,k)],C(n,k,0),both(intro('rfl'),intro(absurd(conflict(n,k)))))
lemma('choose_outside',[n,k,z],[lt(n,k),C(n,k,z)],eq(z,0),
  mp(lt(n,k),left(imp(le(k,n),account(n,k,z)))))
export const outside=(n,k,z,h,d)=>apply('choose_outside',[n,k,z],[h,d])
lemma('choose_from_product',[n,k,z,r,x,y,w],data(n,k,z,r,x,y,w),C(n,k,z),
  both(intro(absurd(conflict(n,k,'hyp',witness(r,'hyp')))),
    intro(witnesses([r,x,y,w],pack('hyp','hyp','hyp','hyp','hyp')))))
export const makeChoose=(n,k,z,r,x,y,w,e,p,q,g,h)=>
  apply('choose_from_product',[n,k,z,r,x,y,w],[e,p,q,g,h])

const opened=data(n,k,z,i,p,q,j)
const claim=mp(le(k,n),right(imp(lt(n,k),eq(z,0))),witness(r,'hyp'))
const sameIndex=addCan(i,r,k,via(n,'hyp',sym()))
const bottom=sameFact(r,w,j,'hyp',setFact(i,r,j,sameIndex))
const product=rw(x,p,sameFact(n,x,p),rw(y,q,sameFact(k,y,q),rw(w,j,bottom,'hyp')))
lemma('choose_product',[n,k,z,r,x,y,w],[C(n,k,z),...facts(n,k,r,x,y,w)],
  balance(x,y,w,z),obtainAll([i,p,q,j],conj(...opened),claim,unpack(opened,'hyp',product)))
export const chooseProd=(n,k,z,r,x,y,w,d,e,p,q,g)=>
  apply('choose_product',[n,k,z,r,x,y,w],[d,e,p,q,g])
export const nzProduct=(y,w,p,q)=>intro(mp(eq(0,mul(y,w)),ne(0,mul(y,w),posMul(y,w,p,q)),sym()))
const base=mul(y,w)
const cancelD=via(mul(base,z),'ring',x,chooseProd(n,k,z,r,x,y,w),
  mul(base,u),sym(chooseProd(n,k,u,r,x,y,w)),'ring')
const equal=mulCancel(z,u,base,cancelD,nzProduct(y,w,factPos(k,y),factPos(r,w)))
const together=gap(r,k,n,readFact(n,x,readFact(k,y,readFact(r,w,equal))),notLt(n,k))
lemma('choose_unique',[n,k,z,u],[C(n,k,z),C(n,k,u)],eq(z,u),
  cases(eq(z,u),lt(n,k),zeroEq(z,u,outside(n,k,z),outside(n,k,u)),together))
export const sameChoose=(n,k,z,u,d,p)=>apply('choose_unique',[n,k,z,u],[d,p])
export const chooseValue=(n,k,z,w,e,p='hyp')=>change(t=>C(n,k,t),z,w,e,p)
export const chooseRow=(n,m,k,z,e,p='hyp')=>change(t=>C(t,k,z),n,m,e,p)
export const chooseCol=(n,k,j,z,e,p='hyp')=>change(t=>C(n,t,z),k,j,e,p)
export const atChoose=(n,k,f,z,h,d='hyp')=>{
  const t=v('result')
  return invoke([t],[C(n,k,t)],f(t),[z],[h],d)
}
export const chooseAt=(n,k,f)=>{
  const t=v('result')
  return all(t,imp(C(n,k,t),f(t)))
}
const empty=use('factorial_start')
lemma('choose_first',[n],[],C(n,0,1),
  readFact(n,x,makeChoose(n,0,1,n,x,1,x,'ring','hyp',empty,'hyp','ring')))
lemma('choose_last',[n],[],C(n,n,1),
  readFact(n,x,makeChoose(n,n,1,0,x,x,1,'ring','hyp','hyp',empty,'ring')))
export const firstChoose=(n,z,h)=>sameChoose(n,0,z,1,h,use('choose_first',n))
export const lastChoose=(n,z,h)=>sameChoose(n,n,z,1,h,use('choose_last',n))
lemma('nat_choose_zero_right',[n,z],[C(n,0,z)],eq(z,1),firstChoose(n,z))
lemma('nat_choose_zero_succ',[k,z],[C(0,s(k),z)],eq(z,0),outside(0,s(k),z,posSucc(k)))
lemma('nat_choose_self',[n,z],[C(n,n,z)],eq(z,1),lastChoose(n,z))
lemma('nat_choose_succ_self',[n,z],[C(n,s(n),z)],eq(z,0),outside(n,s(n),z,refl(s(n))))
lemma('nat_choose_eq_zero_of_lt',[n,k],[lt(n,k)],chooseAt(n,k,t=>eq(t,0)),
  gen(z,intro(outside(n,k,z))))

const nonzero=intro(mp(eq(x,0),factNz(n,x),via(mul(base,z),
  sym(chooseProd(n,k,z,r,x,y,w)),rw(z,0,'hyp'))))
lemma('choose_positive',[n,k,z],[le(k,n),C(n,k,z)],lt(0,z),
  gap(r,k,n,readFact(n,x,readFact(k,y,readFact(r,w,pos(z,nonzero))))))
export const choosePos=(n,k,z,h,p)=>apply('choose_positive',[n,k,z],[h,p])
lemma('nat_choose_pos',[n,k],[le(k,n)],chooseAt(n,k,t=>lt(0,t)),gen(z,intro(choosePos(n,k,z))))
