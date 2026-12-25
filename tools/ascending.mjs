import {vars,v,s,add,mul,eq,lt,imp,impl,all,every,gens,intros,obtain,witness,via,sym,rw,
  lemma,apply,invoke,cases} from './calculus.mjs'
import {prev,ltLe,change,posSucc} from './order.mjs'
import {quotient as Q,sub,factorial as F,ascFactorial as A,descFactorial as Dn} from './graphs.mjs'
import {addCan} from './divisibility.mjs'
import {readFact} from './recursion.mjs'
import {subEq} from './truncated.mjs'
import {readSub,inc} from './log-division.mjs'
import {setFact,factPos} from './fact.mjs'
import {readMulti,exactSub,multiAt} from './multichoose.mjs'
import {readAsc,sameDesc,ascValue,orderedWitness,exactDivide} from './ordered-selections.mjs'
import {setD,atD,stepD,diagonalD,emptyD,posD,finishD} from './descending.mjs'

const [n,k,r,f,x,y,z,t,w,q,a]=vars('input length row orders first second next difference total quotient a')
const sum=add(n,k),sn=inc(n),ik=inc(k)
export const setA=(n,m,k,x,e,h='hyp')=>change(i=>A(i,k,x),n,m,e,h)
export const atA=(n,k,l,x,e,h='hyp')=>change(i=>A(n,i,x),k,l,e,h)
export const ascAt=(n,k,F)=>{const i=v('value');return all(i,imp(A(n,k,i),F(i)))}
export const ascApply=(n,k,F,z,h,p='hyp')=>{
  const i=v('value')
  return invoke([i],[A(n,k,i)],F(i),[z],[h],p)
}

// Reversing a run of consecutive factors gives a descending
// factorial. The row n+k-1 is defined even when both inputs are zero.
const rep=readFact(k,f,readMulti(n,k,y,orderedWitness(f,y,'hyp',multiAt(n,k,y,r),ascValue(n,k,x,f,y))))
lemma('asc_factorial_at_row',[n,k,x,r],[A(n,k,x),sub(sum,1,r)],Dn(r,k,x),rep)
export const rowD=(n,k,x,r,h,p)=>apply('asc_factorial_at_row',[n,k,x,r],[h,p])
export const fromA=(n,k,x,r,h,e='ring')=>rowD(n,k,x,r,h,exactSub(add(n,k),1,r,e))
lemma('nat_add_desc_factorial_eq_asc_factorial_prime',[n,k,r,x,y],[sub(sum,1,r),Dn(r,k,x),A(n,k,y)],
  eq(x,y),sameDesc(r,k,x,y,'hyp',rowD(n,k,y,r)))
lemma('nat_add_desc_factorial_eq_asc_factorial',[n,k,x,y],[Dn(sum,k,x),A(sn,k,y)],
  eq(x,y),sameDesc(sum,k,x,y,'hyp',fromA(sn,k,y,sum)))
lemma('nat_asc_factorial_zero',[n,x],[A(n,0,x)],eq(x,1),readSub(n,1,r,
  apply('nat_desc_factorial_zero',[r,x],[rowD(n,0,x,r,'hyp',change(i=>sub(i,1,r),n,add(n,0),'ring','hyp'))])))
lemma('nat_one_asc_factorial',[k,x,f],[A(1,k,x),F(k,f)],eq(x,f),
  apply('nat_desc_factorial_self',[k,x,f],[fromA(1,k,x,k)]))

const extra=fromA(n,ik,z,sum)
const shifted=stepD(sum,k,z,n,y,extra,exactSub(sum,k,n),fromA(s(n),k,y,sum))
lemma('asc_factorial_shift',[n,k,z,y],[A(n,ik,z),A(s(n),k,y)],eq(z,mul(n,y)),shifted)
export const moveA=(n,k,z,y,h,e)=>apply('asc_factorial_shift',[n,k,z,y],[h,e])
lemma('nat_asc_factorial_of_sub',[a,k,r,t,y,w,z],
  [sub(a,k,r),sub(a,k,t),A(inc(t),k,y),sub(a,k,w),A(w,ik,z)],eq(mul(r,y),z),
  via(mul(w,y),rw(r,w,apply('sub_unique',[a,k,r,w])),
    sym(moveA(w,k,z,y,'hyp',setA(inc(t),s(w),k,y,rw(t,w,apply('sub_unique',[a,k,t,w])))))))
lemma('nat_zero_asc_factorial',[k,z],[A(0,s(k),z)],eq(z,0),
  readAsc(1,k,y,via(mul(0,y),moveA(0,k,z,y,atA(0,s(k),ik,z,'ring')),'ring')))

const next=fromA(n,s(k),z,sum)
const zeroCase=via(0,emptyD(sum,s(k),z,change(i=>lt(i,s(k)),0,sum,sym(),posSucc(k)),next),sym(rw(sum,0,'hyp')))
const sumNext=via(inc(r),'ring',sym(rw(sum,s(r),'hyp')))
const known=exactSub(sum,1,r,sumNext)
const atR=rowD(n,k,x,r,'hyp',known)
const lift=setD(sum,inc(r),ik,z,rw(sum,s(r),'hyp'),atD(sum,s(k),ik,z,'ring',next))
const nonzeroCase=obtain(r,eq(sum,s(r)),prev(sum),
  via(mul(inc(r),x),diagonalD(r,k,z,x,lift,atR),sym(rw(sum,s(r),'hyp'))))
lemma('nat_asc_factorial_succ',[n,k,z,x],[A(n,s(k),z),A(n,k,x)],eq(z,mul(sum,x)),
  cases(eq(z,mul(sum,x)),eq(sum,0),zeroCase,nonzeroCase))
export const stepA=(n,k,z,x,h,e)=>apply('nat_asc_factorial_succ',[n,k,z,x],[h,e])
lemma('nat_succ_asc_factorial',[n,k,y,x],[A(s(n),k,y),A(n,k,x)],eq(mul(n,y),mul(sum,x)),
  readAsc(n,s(k),z,via(z,sym(moveA(n,k,z,y,atA(n,s(k),ik,z,'ring'))),stepA(n,k,z,x))))

const reduced=finishD(sum,k,n,f,x,w,witness(n),exactSub(sum,k,n),'hyp',fromA(sn,k,x,sum))
lemma('nat_factorial_mul_asc_factorial',[n,k,f,x,w],[F(n,f),A(sn,k,x),F(sum,w)],
  eq(mul(f,x),w),reduced)
export const finishA=(n,k,f,x,w,p,h,e)=>apply('nat_factorial_mul_asc_factorial',[n,k,f,x,w],[p,h,e])
lemma('nat_asc_factorial_eq_div',[n,k,x,w,f,q],[A(sn,k,x),F(sum,w),F(n,f),Q(w,f,q)],
  eq(x,q),exactDivide(w,f,x,q,factPos(n,f),finishA(n,k,f,x,w)))

const knownInput=via(add(1,r),'ring',subEq(n,1,r))
const rowTotal=addCan(add(r,k),t,1,
  via(sum,rw(n,add(1,r),sym(subEq(n,1,r))),sym(subEq(sum,1,t,ltLe(0,n,sum,'hyp',witness(k))))))
const advanced=finishA(r,k,f,x,w,'hyp',setA(n,inc(r),k,x,sym(knownInput)),setFact(t,add(r,k),w,sym(rowTotal)))
const data=[sub(n,1,r),F(r,f),A(n,k,x),sub(sum,1,t),F(t,w)]
lemma('asc_factorial_complete',[n,k,r,f,x,t,w],[lt(0,n),...data],eq(mul(f,x),w),advanced)
const full=apply('asc_factorial_complete',[n,k,r,f,x,t,w])
lemma('nat_factorial_mul_asc_factorial_prime',[n,k],[lt(0,n)],
  every([r,f,x,t,w],impl(...data,eq(mul(f,x),w))),gens([r,f,x,t,w],intros(5,full)))
lemma('nat_asc_factorial_eq_div_prime',[n,k],[lt(0,n)],
  every([x,t,w,r,f,q],impl(A(n,k,x),sub(sum,1,t),F(t,w),sub(n,1,r),F(r,f),Q(w,f,q),eq(x,q))),
  gens([x,t,w,r,f,q],intros(6,exactDivide(w,f,x,q,factPos(r,f),full))))
lemma('nat_asc_factorial_pos',[n,k,x],[A(sn,k,x)],lt(0,x),
  posD(sum,k,x,witness(n),fromA(sn,k,x,sum)))
