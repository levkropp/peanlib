import {vars,v,s,mul,eq,lt,le,imp,impl,all,every,gen,gens,intro,intros,mp,both,via,sym,
  rw,lemma,apply,use,invoke,congr} from './calculus.mjs'
import {refl,times,ltLe,convert,change,notLe,notLt,posSucc} from './order.mjs'
import {quotient as Q,sub,factorial as F,choose as B,descFactorial as Dn} from './graphs.mjs'
import {iff} from './divisibility.mjs'
import {readFact} from './recursion.mjs'
import {subEq} from './truncated.mjs'
import {inc} from './log-division.mjs'
import {nonzero} from './prime.mjs'
import {stepFact,setFact,factPos} from './fact.mjs'
import {chooseProd,choosePos} from './choose.mjs'
import {readChoose,nextCol} from './pascal.mjs'
import {columnStep} from './choose-step.mjs'
import {readDesc,descValue,exactDivide} from './ordered-selections.mjs'

const [n,k,r,x,y,z,f,w,j,q,b,a,u,t]=vars('row length remainder first second next orders final m ways upper lower current result')
const ik=inc(k),sn=inc(n)
export const setD=(n,m,k,z,e,h='hyp')=>change(i=>Dn(i,k,z),n,m,e,h)
export const atD=(n,k,l,z,e,h='hyp')=>change(i=>Dn(n,i,z),k,l,e,h)
export const descAt=(n,k,F)=>{const i=v('desc');return all(i,imp(Dn(n,k,i),F(i)))}
export const descApply=(n,k,F,z,d,h='hyp')=>{
  const i=v('desc')
  return invoke([i],[Dn(n,k,i)],F(i),[z],[d],h)
}
const first=use('factorial_start'),one=use('factorial_at_one')
lemma('nat_desc_factorial_zero',[n,z],[Dn(n,0,z)],eq(z,1),
  via(mul(1,1),descValue(n,0,z,1,1,'hyp',first,use('choose_first',n)),'ring'))
lemma('nat_desc_factorial_one',[n,z],[Dn(n,1,z)],eq(z,n),
  via(mul(1,n),descValue(n,1,z,1,n,'hyp',one,use('choose_singleton',n)),'ring'))
lemma('nat_desc_factorial_self',[n,z,f],[Dn(n,n,z),F(n,f)],eq(z,f),
  via(mul(f,1),descValue(n,n,z,f,1,'hyp','hyp',use('choose_last',n)),'ring'))

// Put the two consecutive ordering counts over the same k!, then
// use the adjacent column or the adjacent diagonal of Pascal's triangle.
const extend=(row,c,product)=>{
  const right=mul(f,mul(q,s(k)))
  const larger=descValue(row,ik,z,mul(s(k),f),q,'hyp',setFact(s(k),ik,mul(s(k),f),'ring',stepFact(k,f)))
  const proof=via(mul(mul(s(k),f),q),larger,right,'ring',mul(f,mul(y,c)),
    congr(j,mul(f,j),mul(q,s(k)),mul(y,c),product),sym(rw(x,mul(f,y),descValue(n,k,x,f,y))))
  return readFact(k,f,readChoose(n,k,y,readChoose(row,ik,q,proof)))
}
lemma('nat_desc_factorial_succ',[n,k,z,r,x],[Dn(n,ik,z),sub(n,k,r),Dn(n,k,x)],eq(z,mul(r,x)),
  extend(n,r,columnStep(n,k,y,q,r,'hyp',nextCol(n,k,q))))
lemma('nat_succ_desc_factorial_succ',[n,k,z,x],[Dn(sn,ik,z),Dn(n,k,x)],eq(z,mul(sn,x)),
  extend(sn,sn,via(mul(q,ik),'ring',mul(sn,y),sym(apply('nat_add_one_mul_choose_eq',[n,k,y,q])),'ring')))
export const stepD=(n,k,z,r,x,h,e,p)=>apply('nat_desc_factorial_succ',[n,k,z,r,x],[h,e,p])
export const diagonalD=(n,k,z,x,h,p)=>apply('nat_succ_desc_factorial_succ',[n,k,z,x],[h,p])
lemma('nat_succ_desc_factorial',[n,k,r,z,x],[sub(sn,k,r),Dn(sn,k,z),Dn(n,k,x)],eq(mul(r,z),mul(sn,x)),
  readDesc(sn,ik,y,via(y,sym(stepD(sn,k,y,r,z)),diagonalD(n,k,y,x))))

// The value is positive exactly inside the triangle.
const empty=apply('choose_empty',[n,k])
lemma('desc_factorial_empty',[n,k,z],[lt(n,k),Dn(n,k,z)],eq(z,0),
  readFact(k,f,via(mul(f,0),descValue(n,k,z,f,0,'hyp','hyp',empty),'ring')))
export const emptyD=(n,k,z,h,p)=>apply('desc_factorial_empty',[n,k,z],[h,p])
lemma('nat_zero_desc_factorial_succ',[k,z],[Dn(0,ik,z)],eq(z,0),
  emptyD(0,ik,z,convert(1,ik,1,s(k),posSucc(k))))
lemma('desc_factorial_positive',[n,k,z],[le(k,n),Dn(n,k,z)],lt(0,z),
  readChoose(n,k,y,ltLe(0,y,z,choosePos(n,k,y),apply('nat_choose_le_desc_factorial',[n,k,y,z]))))
export const posD=(n,k,z,h,p)=>apply('desc_factorial_positive',[n,k,z],[h,p])
const isEmpty=descAt(n,k,t=>eq(t,0)),positive=descAt(n,k,t=>lt(0,t))
const bad=readDesc(n,k,z,mp(eq(z,0),nonzero(z,posD(n,k,z)),descApply(n,k,t=>eq(t,0),z)))
lemma('nat_desc_factorial_eq_zero_iff_lt',[n,k],[],iff(isEmpty,lt(n,k)),both(
  intro(notLe(k,n,intro(bad))),intro(gen(z,intro(emptyD(n,k,z))))))
const impossible=readDesc(n,k,z,mp(eq(z,0),nonzero(z,descApply(n,k,t=>lt(0,t),z)),emptyD(n,k,z)))
lemma('nat_desc_factorial_pos',[n,k],[],iff(positive,le(k,n)),both(
  intro(notLt(n,k,intro(impossible))),intro(gen(z,intro(posD(n,k,z))))))

// Dividing n! by (n-k)! is valid when k ≤ n. The order of the
// two equalities below matters because division is truncated.
const data=[sub(n,k,r),F(r,u),Dn(n,k,z),F(n,w)]
const toFull=via(mul(mul(f,u),y),rw(z,mul(f,y),descValue(n,k,z,f,y)),
  chooseProd(n,k,y,r,w,f,u,'hyp',subEq(n,k,r)))
lemma('desc_factorial_complete',[n,k,r,u,z,w],[le(k,n),...data],eq(mul(u,z),w),
  readFact(k,f,readChoose(n,k,y,toFull)))
export const finishD=(n,k,r,u,z,w,h,p,g,t,d)=>apply('desc_factorial_complete',[n,k,r,u,z,w],[h,p,g,t,d])
lemma('nat_factorial_mul_desc_factorial',[n,k],[le(k,n)],
  every([r,u,z,w],impl(...data,eq(mul(u,z),w))),gens([r,u,z,w],intros(4,finishD(n,k,r,u,z,w))))
lemma('nat_desc_factorial_eq_div',[n,k],[le(k,n)],
  every([z,w,r,u,q],impl(Dn(n,k,z),F(n,w),sub(n,k,r),F(r,u),Q(w,u,q),eq(z,q))),
  gens([z,w,r,u,q],intros(5,exactDivide(w,u,z,q,factPos(r,u),finishD(n,k,r,u,z,w)))))

export const chooseMono=(a,b,k,x,y,p,h,e)=>{
  const [i,j]=vars('left right')
  return invoke([i,j],[B(a,k,i),B(b,k,j)],le(i,j),[x,y],[h,e],apply('nat_choose_le_choose',[a,b,k],[p]))
}
const increasing=convert(x,z,mul(f,y),mul(f,q),times(f,f,y,q,refl(f),chooseMono(a,b,k,y,q)),
  descValue(a,k,x,f,y),sym(descValue(b,k,z,f,q)))
lemma('nat_desc_factorial_le',[k,a,b],[le(a,b)],every([x,z],impl(Dn(a,k,x),Dn(b,k,z),le(x,z))),
  gens([x,z],intros(2,readFact(k,f,readChoose(a,k,y,readChoose(b,k,q,increasing))))))
