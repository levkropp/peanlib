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
import {balance,outside,makeChoose,chooseProd,nzProduct,sameChoose,chooseValue,chooseRow,
  chooseCol,atChoose,chooseAt,firstChoose,lastChoose,choosePos} from './choose.mjs'
import {pascal,readChoose,stepChoose,nextCol,nextRow,previous} from './pascal.mjs'
import {triple,exactQ,reflect,symmetry} from './choose-factorial.mjs'

const [n,k,r,x,y,p,q,u,t,m,l,g,z,d,w]=vars(
  'row col remainder current next numerator first second temp m l g z d w')
const a=s(n),b=s(k),sum=add(x,y)
const first=apply('choose_empty',[0,1],[refl(1)])
const next=chooseValue(a,1,add(1,n),a,'ring',pascal(n,0,1,n,use('choose_first',n)))
lemma('choose_singleton',[],[],all(n,C(n,1,n)),induct(n,first,next))
lemma('nat_choose_one_right',[n,x],[C(n,1,x)],eq(x,n),
  sameChoose(n,1,x,n,'hyp',use('choose_singleton',n)))
lemma('nat_choose_succ_self_right',[n,x],[C(inc(n),n,x)],eq(x,inc(n)),
  symmetry(inc(n),n,1,x,inc(n),'rfl','hyp',use('choose_singleton',inc(n))))

// Compare two adjacent coefficients after clearing the shared
// nonzero product k! * (n-k)! from both sides of the identity.
const den=mul(q,u)
const nz=nzProduct(q,u,factPos(k,q),factPos(r,u))
const raised=via(s(add(k,r)),'ring',congr(t,s(t),add(k,r),n))
const bothRaised=chooseProd(a,b,y,r,mul(a,p),mul(b,q),u,'hyp',raised,stepFact(n,p),stepFact(k,q))
const pair=via(mul(a,triple(q,u,x)),'ring',mul(a,p),congr(t,mul(a,t),triple(q,u,x),p,
  chooseProd(n,k,x,r,p,q,u)),triple(mul(b,q),u,y),sym(bothRaised),'ring')
const regular=gap(r,k,n,readFact(n,p,readFact(k,q,readFact(r,u,
  mulCancel(mul(a,x),mul(y,b),den,pair,nz)))),notLt(n,k))
const edge=rw(x,0,outside(n,k,x),rw(y,0,outside(a,b,y,succLe(a,k))))
lemma('choose_raise',[n,k,x,y],[C(n,k,x),C(a,b,y)],eq(mul(a,x),mul(y,b)),
  cases(eq(mul(a,x),mul(y,b)),lt(n,k),edge,regular))
export const raise=(n,k,x,y,h,g)=>apply('choose_raise',[n,k,x,y],[h,g])
lemma('nat_add_one_mul_choose_eq',[n,k,x,y],[C(n,k,x),C(inc(n),inc(k),y)],
  eq(mul(inc(n),x),mul(y,inc(k))),via(mul(a,x),'ring',mul(y,b),
    raise(n,k,x,y,'hyp',nextCol(a,k,y,nextRow(n,inc(k),y))),'ring'))

const cross=raise(n,k,x,sum,'hyp',pascal(n,k,x,y))
const adjusted=via(mul(sum,b),'ring',mul(a,x),sym(cross),rw(n,add(k,r),sym(subEq(n,k,r,notLt(n,k)))))
const rightRule=addRightCan(mul(y,b),mul(x,r),mul(x,b),adjusted)
const above=rw(x,0,outside(n,k,x),rw(y,0,outside(n,b,y,ltLe(n,k,b,'hyp',use('le_succ',k)))))
lemma('choose_column_step',[n,k,x,y,r],[C(n,k,x),C(n,b,y),sub(n,k,r)],eq(mul(y,b),mul(x,r)),
  cases(eq(mul(y,b),mul(x,r)),lt(n,k),above,rightRule))
export const columnStep=(n,k,x,y,r,h,g,d)=>apply('choose_column_step',[n,k,x,y,r],[h,g,d])
lemma('nat_choose_succ_right_eq',[n,k,y,x,r],[C(n,inc(k),y),C(n,k,x),sub(n,k,r)],
  eq(mul(y,inc(k)),mul(x,r)),via(mul(y,b),'ring',columnStep(n,k,x,y,r,'hyp',nextCol(n,k,y))))

const ik=inc(n)
const subStep=addCan(s(u),r,k,via(ik,rw(n,add(k,u),sym()),
  sym(subEq(ik,k,r,trans(k,n,ik,notLt(n,k),witness(1))))))
const retained=reflect(a,k,s(u),y,via(s(add(k,u)),'ring',congr(t,s(t),add(k,u),n)),nextRow(n,k,y))
const existsPrev=gap(u,k,n,via(mul(a,x),'ring',mul(y,s(u)),
  raise(n,u,x,y,reflect(n,k,u,x),retained),congr(t,mul(y,t),s(u),r,subStep)),notLt(n,k))
const past=rw(x,0,outside(n,k,x),rw(r,0,subZero(ik,k,r,change(t=>le(t,k),a,ik,'ring','hyp'))))
lemma('nat_choose_mul_succ_eq',[n,k,x,y,r],[C(n,k,x),C(ik,k,y),sub(ik,k,r)],
  eq(mul(x,ik),mul(y,r)),cases(eq(mul(x,ik),mul(y,r)),lt(n,k),past,existsPrev))

// The two-element coefficient is the triangular number n(n-1)/2.
const triangle=mul(n,r)
const product=via(mul(y,2),'ring',columnStep(n,1,n,y,r,use('choose_singleton',n)))
const exact=apply('division_quotient',[triangle,2,y,0],[
  both(posSucc(1),via(mul(2,y),'ring',product))])
lemma('nat_choose_two_right',[n,y,r,q],[C(n,2,y),sub(n,1,r),Q(triangle,2,q)],
  eq(y,q),apply('quotient_unique',[triangle,2,y,q],[exact]))
export const triangleValue=(n,y,r,q,h,p,d)=>apply('nat_choose_two_right',[n,y,r,q],[h,p,d])
const result=readChoose(n,2,y,via(add(n,y),sym(triangleValue(ik,add(n,y),u,z,
  chooseRow(a,ik,2,add(n,y),'ring',pascal(n,1,n,y,use('choose_singleton',n))))),
  rw(y,q,triangleValue(n,y,r,q))))
lemma('nat_triangle_succ',[n,u,z,r,q],[sub(ik,1,u),Q(mul(ik,u),2,z),sub(n,1,r),Q(triangle,2,q)],
  eq(z,add(q,n)),result)
