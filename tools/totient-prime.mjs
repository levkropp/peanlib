import {vars,s,add,mul,eq,lt,neg,imp,impl,all,every,gens,intro,intros,mp,obtain,via,sym,rw,
  lemma,apply,use,have,spec,invoke,induct,cases} from './calculus.mjs'
import {fromEq,prev,conflict,leLt,weaken,change} from './order.mjs'
import {coprime as C,odd as O,sub,totient as T} from './graphs.mjs'
import {divides as dvd,prime as Pr} from './sequence.mjs'
import {addRightCan,dvdLE} from './divisibility.mjs'
import {subEq} from './truncated.mjs'
import {factorLeft} from './scaling.mjs'
import {flipC} from './coprime.mjs'
import {bound,primeNz,primeC,primeNotDvd} from './prime.mjs'
import {coprimeCount as H} from './count-graph.mjs'
import {countAt,withTotient,countsAgree,sameTotient} from './counting.mjs'
import {setCount,setInput,setTot,hit,miss,ifHit,ifMiss,t1} from './totient.mjs'
import {cProduct,cLeft,cRight,cycles} from './totient-period.mjs'

// Count points lost when the new factor p does not divide n. At the
// beginning of each length-p block, the loss is one exactly when the
// block number is coprime to n. Interior positions have identical counts.
const [p,n,i,j,k,x,y,z,u,w,t,r]=vars('prime number block offset position count next loss before old t pred')
const m=mul(p,n),K=mul(p,i)
const premise=(p,n,k,i,y,z)=>[H(mul(p,n),k,y),H(n,i,z)]
const matches=(p,n,k,i)=>{
  const [y,z]=vars('retained lost')
  return every([y,z],impl(...premise(p,n,k,i,y,z),H(n,k,add(y,z))))
}
const combine=(k,i,y,z,h)=>{
  const [a,b]=vars('retained lost')
  return invoke([a,b],premise(p,n,k,i,a,b),H(n,k,add(a,b)),[y,z],[],h)
}
const target=H(n,s(k),add(y,z))
const interior=(yes)=>{
  const value=add(u,z)
  const newY=yes?ifHit(m,k,u,y,cProduct(p,n,k)):
    ifMiss(m,k,u,y,intro(mp(C(n,k),'hyp',cRight(p,n,k))))
  const newCount=yes?hit(n,k,value):miss(n,k,value)
  return setCount(n,s(k),yes?s(value):value,add(y,z),rw(y,yes?s(u):u,newY),newCount)
}
lemma('coprime_count_interior',[p,n,k,i],[C(p,k),matches(p,n,k,i)],matches(p,n,s(k),i),
  gens([y,z],intros(2,countAt(m,k,u,have(H(n,k,add(u,z)),combine(k,i,u,z),
    cases(target,C(n,k),interior(true),interior(false)))))))

const excluded=intro(mp(dvd(p,K),primeNotDvd(p,K,'hyp',cLeft(p,n,K)),factorLeft(p,i)))
const retained=ifMiss(m,K,u,y,excluded)
const atMultiple=flipC(K,n,cProduct(p,i,n,primeC(p,n),flipC(n,i)))
const missMultiple=intro(mp(C(n,i),'hyp',flipC(i,n,cRight(p,i,n,flipC(n,K)))))
const boundary=yes=>{
  const value=add(u,w)
  const newZ=yes?ifHit(n,i,w,z):ifMiss(n,i,w,z)
  const newCount=yes?hit(n,K,value,'hyp',atMultiple):miss(n,K,value,'hyp',missMultiple)
  return setCount(n,s(K),yes?s(value):value,add(y,z),
    rw(y,u,retained,rw(z,yes?s(w):w,newZ)),newCount)
}
const first=countAt(m,K,u,countAt(n,i,w,have(H(n,K,add(u,w)),combine(K,i,u,w),
  cases(H(n,s(K),add(y,z)),C(n,i),boundary(true),boundary(false)))))
lemma('coprime_count_boundary',[p,n,i],[Pr(p),neg(dvd(p,n)),matches(p,n,K,i)],matches(p,n,s(K),s(i)),
  gens([y,z],intros(2,first)))

const inside=add(K,s(j)),parts=[Pr(p),neg(dvd(p,n)),matches(p,n,K,i)]
const coprime=primeC(p,inside,'hyp',intro(conflict(s(j),p,'hyp',dvdLE(p,s(j),
  apply('dvd_remove_left',[p,K,s(j)],[factorLeft(p,i)]),['nz',j]))))
const prior=mp(lt(j,p),'hyp',leLt(j,s(j),p,use('le_succ',j)))
const oneMore=apply('coprime_count_interior',[p,n,inside,s(i)],[coprime,prior])
const block=k=>matches(p,n,k,s(i))
lemma('coprime_count_block',[p,n,i],parts,all(j,imp(lt(j,p),block(inside))),
  induct(j,intro(change(block,s(K),add(K,1),'ring',apply('coprime_count_boundary',[p,n,i]))),
    intro(change(block,s(inside),add(K,s(s(j))),'ring',oneMore))))
const last=invoke([j],[lt(j,p)],block(inside),[r],
  [fromEq(s(r),p,sym())],apply('coprime_count_block',[p,n,i]))
const finish=obtain(r,eq(p,s(r)),prev(p,primeNz(p)),
  change(block,add(K,s(r)),mul(p,s(i)),rw(p,s(r),'hyp'),last))
const start=gens([y,z],intros(2,setCount(n,0,z,add(y,z),
  sym(rw(y,0,apply('coprime_count_at_zero',[m,y]))),'hyp')))
lemma('coprime_count_partition',[p,n],[Pr(p),neg(dvd(p,n))],all(i,matches(p,n,K,i)),
  induct(i,change(t=>matches(p,n,t,0),0,mul(p,0),'ring',start),finish))

const atN=spec(i,matches(p,n,K,i),n,apply('coprime_count_partition',[p,n]))
const equality=countsAgree(n,m,add(y,x),mul(p,x),combine(m,n,y,x,atN),cycles(p,n,x))
lemma('totient_prime_balance',[p,n,x,y],[Pr(p),neg(dvd(p,n)),T(n,x),T(m,y)],eq(add(y,x),mul(p,x)),equality)
const factorValue=addRightCan(y,mul(r,x),x,via(mul(p,x),apply('totient_prime_balance',[p,n,x,y]),rw(p,s(r),sym())))
lemma('totient_new_prime',[p,n,x,r],[Pr(p),neg(dvd(p,n)),T(n,x),eq(s(r),p)],T(m,mul(r,x)),
  withTotient(m,y,setTot(m,y,mul(r,x),factorValue)))
export const primeStep=(p,n,x,r,h,e,d,f)=>apply('totient_new_prime',[p,n,x,r],[h,e,d,f])
export const predPrime=(p,r,h,e)=>via(add(1,r),'ring',subEq(p,1,r,weaken(1,p,bound(p,h)),e))
const row=primeStep(p,n,x,r,'hyp','hyp','hyp',predPrime(p,r))
lemma('nat_totient_mul_of_prime_of_not_dvd',[p,n],[Pr(p),neg(dvd(p,n))],
  every([y,r,x],impl(T(m,y),sub(p,1,r),T(n,x),eq(y,mul(r,x)))),
  gens([y,r,x],intros(3,sameTotient(m,y,mul(r,x),'hyp',row))))
const twoStep=primeStep(2,n,x,1,use('nat_prime_two'),apply('odd_not_two_dvd_nat',[n]),'hyp','rfl')
lemma('nat_totient_two_mul_of_odd',[n],[O(n)],every([y,x],impl(T(mul(2,n),y),T(n,x),eq(y,x))),
  gens([y,x],intros(2,via(mul(1,x),sameTotient(mul(2,n),y,mul(1,x),'hyp',twoStep),'ring'))))
export const phiPrime=(p,r,h,e)=>setInput(mul(p,1),p,r,'ring',
  setTot(mul(p,1),mul(r,1),r,'ring',primeStep(p,1,1,r,h,apply('nat_prime_not_dvd_one',[p],[h]),t1,e)))
lemma('nat_totient_prime',[p],[Pr(p)],every([x,r],impl(T(p,x),sub(p,1,r),eq(x,r))),
  gens([x,r],intros(2,sameTotient(p,x,r,'hyp',phiPrime(p,r,'hyp',predPrime(p,r))))))
