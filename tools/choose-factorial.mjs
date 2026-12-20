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

const [n,k,r,x,y,w,z,q,a,b,t,i]=vars('row column offset numerator first second coefficient quotient a b t i')
export const triple=(a,b,c)=>mul(mul(a,b),c)
const common=[C(n,k,z),F(k,y),sub(n,k,r),F(r,w),F(n,x)]
const calculated=chooseProd(n,k,z,r,x,y,w,'hyp',subEq(n,k,r))
lemma('nat_choose_mul_factorial_mul_factorial',[n,k],[le(k,n)],
  every([z,y,r,w,x],impl(...common,eq(triple(z,y,w),x))),
  gens([z,y,r,w,x],intros(5,via(triple(y,w,z),'ring',calculated))))
const product=mul(y,w)
const explicit=apply('division_quotient',[x,product,z,0],[
  both('hyp',via(mul(product,z),'ring','hyp'))])
lemma('exact_quotient_value',[x,y,w,z,q],[lt(0,product),balance(x,y,w,z),Q(x,product,q)],
  eq(z,q),apply('quotient_unique',[x,product,z,q],[explicit]))
export const exactQ=(x,y,w,z,q,p,e,h)=>apply('exact_quotient_value',[x,y,w,z,q],[p,e,h])
const positive=posMul(y,w,factPos(k,y),factPos(r,w))
lemma('nat_choose_eq_factorial_div_factorial',[n,k],[le(k,n)],
  every([z,x,y,r,w,q],impl(C(n,k,z),F(n,x),F(k,y),sub(n,k,r),F(r,w),Q(x,product,q),eq(z,q))),
  gens([z,x,y,r,w,q],intros(6,exactQ(x,y,w,z,q,positive,calculated))))
lemma('nat_factorial_mul_factorial_dvd_factorial',[n,k],[le(k,n)],
  every([y,r,w,x],impl(F(k,y),sub(n,k,r),F(r,w),F(n,x),dvd(product,x))),
  gens([y,r,w,x],intros(4,readChoose(n,k,z,witness(z,calculated)))))
const sum=add(a,b)
const total=via(triple(w,y,z),'ring',chooseProd(sum,b,z,a,x,w,y,'hyp','ring'))
const given=[C(sum,b,z),F(a,y),F(b,w),F(sum,x)]
lemma('nat_add_choose_mul_factorial_mul_factorial',[a,b,z,y,w,x],given,eq(triple(z,y,w),x),
  via(triple(y,w,z),'ring',total))
lemma('nat_add_choose',[a,b,z,x,y,w,q],
  [C(sum,b,z),F(sum,x),F(a,y),F(b,w),Q(x,product,q)],eq(z,q),
  exactQ(x,y,w,z,q,posMul(y,w,factPos(a,y),factPos(b,w)),total))
lemma('nat_factorial_mul_factorial_dvd_factorial_add',[a,b,y,w,x],[F(a,y),F(b,w),F(sum,x)],
  dvd(product,x),readChoose(sum,b,z,witness(z,total)))

// Symmetry just exchanges the two factorial witnesses.
const swap=makeChoose(n,r,z,k,x,w,y,via(add(k,r),'ring','hyp'),'hyp','hyp','hyp',
  via(triple(y,w,z),'ring',chooseProd(n,k,z,r,x,y,w)))
lemma('choose_reflect',[n,k,r,z],[eq(add(k,r),n),C(n,k,z)],C(n,r,z),
  readFact(n,x,readFact(k,y,readFact(r,w,swap))))
export const reflect=(n,k,r,z,e,h)=>apply('choose_reflect',[n,k,r,z],[e,h])
export const symmetry=(n,k,r,z,w,e,d,p)=>sameChoose(n,r,z,w,reflect(n,k,r,z,e,d),p)
lemma('nat_choose_symm',[n,k],[le(k,n)],every([r,z,q],impl(sub(n,k,r),C(n,r,z),C(n,k,q),eq(z,q))),
  gens([r,z,q],intros(3,sym(symmetry(n,k,r,q,z,subEq(n,k,r))))))
lemma('nat_choose_symm_of_eq_add',[n,k,r],[eq(n,add(k,r))],
  every([z,q],impl(C(n,k,z),C(n,r,q),eq(z,q))),gens([z,q],intros(2,symmetry(n,k,r,z,q,sym()))))
lemma('nat_choose_symm_add',[a,b,z,q],[C(sum,a,z),C(sum,b,q)],eq(z,q),symmetry(sum,a,b,z,q,'rfl'))
const odd=inc(mul(2,n))
lemma('nat_choose_symm_half',[n,z,q],[C(odd,inc(n),z),C(odd,n,q)],eq(z,q),
  symmetry(odd,inc(n),n,z,q,'ring'))
