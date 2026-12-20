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
import {columnStep,raise} from './choose-step.mjs'
import {lowerQ,upperQ,toQuot} from './division.mjs'

// The column step y*(k+1) = x*(n-k) gives monotonicity to the
// midpoint. The remaining columns follow by reflection.
const [n,k,q,r,x,y,z,i,j,w,t,m]=vars('row column middle remainder current next result offset j w t m')
const lb=lowerQ(n,2,q)
const sum=add(s(k),k)
const low=trans(sum,mul(2,q),n,convert(sum,mul(2,q),sum,add(q,q),
  plus(s(k),q,k,q,'hyp',weaken(k,q))),lb)
const room=trans(k,sum,n,witness(s(k)),low)
const enough=cancel(s(k),r,k,change(t=>le(sum,t),n,add(r,k),
  via(add(k,r),sym(subEq(n,k,r,room)),'ring'),low))
const bound=times(x,x,s(k),r,refl(x),enough)
const narrow=notLt(y,x,intro(conflict(mul(y,s(k)),mul(x,s(k)),
  timesLt(y,x,s(k),s(k),'hyp',posSucc(k),refl(s(k))),
  change(t=>le(mul(x,s(k)),t),mul(x,r),mul(y,s(k)),sym(columnStep(n,k,x,y,r)),bound))))
lemma('choose_grows_below_middle',[n,k,q,x,y],[Q(n,2,q),lt(k,q),C(n,k,x),C(n,s(k),y)],
  le(x,y),readSub(n,k,r,narrow))
export const beforeMiddle=(n,k,q,x,y,f,h,d,e)=>apply('choose_grows_below_middle',[n,k,q,x,y],[f,h,d,e])
const below=all(q,imp(Q(n,2,q),lt(k,q)))
const lowHyp=invoke([t],[Q(n,2,t)],lt(k,t),[q])
lemma('nat_choose_le_succ_of_lt_half_left',[k,n],[below],
  every([x,y],impl(C(n,k,x),C(n,inc(k),y),le(x,y))),
  gens([x,y],intros(2,readQ(n,2,q,beforeMiddle(n,k,q,x,y,'hyp',lowHyp,'hyp',nextCol(n,k,y))))))

const upto=i=>all(y,impl(le(add(k,i),q),C(n,add(k,i),y),le(x,y)))
const init=fromEq(x,y,sameChoose(n,k,x,y,'hyp',chooseCol(n,add(k,0),k,y,'ring')))
const index=add(k,i),next=add(k,s(i))
const strictIndex=change(t=>le(t,q),next,s(index),'ring','hyp')
const ih=invoke([t],[le(index,q),C(n,index,t)],le(x,t),[w],[weaken(index,q,strictIndex)])
const advance=readChoose(n,index,w,trans(x,w,y,ih,
  beforeMiddle(n,index,q,w,y,'hyp',strictIndex,'hyp',chooseCol(n,next,s(index),y,'ring'))))
lemma('choose_upto_middle',[n,k,q,x],[Q(n,2,q),C(n,k,x)],all(i,upto(i)),
  induct(i,gen(y,intros(2,init)),gen(y,intros(2,advance))))
const byOffset=invoke([j,t],[le(add(k,j),q),C(n,add(k,j),t)],le(x,t),[i,y],
  [fromEq(index,q,'hyp'),chooseCol(n,q,index,y,sym())],apply('choose_upto_middle',[n,k,q,x]))
lemma('choose_before_middle',[n,k,q,x,y],[Q(n,2,q),le(k,q),C(n,k,x),C(n,q,y)],
  le(x,y),gap(i,k,q,byOffset))
const toMid=(n,k,q,x,y,h,d,e,f)=>apply('choose_before_middle',[n,k,q,x,y],[h,d,e,f])
const early=all(q,imp(Q(n,2,q),le(k,q)))
lemma('nat_choose_le_middle_of_le_half_left',[n,k],[early],
  every([x,q,y],impl(C(n,k,x),Q(n,2,q),C(n,q,y),le(x,y))),
  gens([x,q,y],intros(3,toMid(n,k,q,x,y,'hyp',invoke([t],[Q(n,2,t)],le(k,t),[q])))))

const cap=mul(2,s(q))
const contradiction=convert(cap,n,add(s(q),s(q)),add(k,r),
  plus(s(q),k,s(q),r,notLe(k,q)),'ring','hyp')
const mirrored=notLt(q,r,intro(conflict(n,cap,upperQ(n,2,q,posSucc(1)),contradiction)))
const late=gap(r,k,n,toMid(n,r,q,x,y,'hyp',mirrored,reflect(n,k,r,x)),notLt(n,k))
const past=change(t=>le(t,y),0,x,sym(outside(n,k,x)),zero(y))
lemma('nat_choose_le_middle',[k,n,x,q,y],[C(n,k,x),Q(n,2,q),C(n,q,y)],le(x,y),
  cases(le(x,y),le(k,q),toMid(n,k,q,x,y),cases(le(x,y),lt(n,k),past,late)))
