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

const [n,m,k,i,j,u,x,y,z,t,p,q,r]=vars('row target column i j earlier value next z t p q r')
const rise=eq(k,s(i))
const previousValue=chooseCol(n,k,s(i),x,'hyp'),newValue=chooseCol(s(n),k,s(i),y,'hyp')
const total=stepChoose(n,i,y,u,x,newValue,'hyp',previousValue)
const same=fromEq(x,y,via(1,firstChoose(n,x,chooseCol(n,k,0,x,'hyp')),
  sym(firstChoose(s(n),y,chooseCol(s(n),k,0,y,'hyp')))))
const getStep=d=>obtain(i,rise,prev(k),readChoose(n,i,u,d))
const grow=getStep(witness(u,via(add(u,x),'ring',sym(total))))
lemma('nat_choose_le_succ',[n,k,x,y],[C(n,k,x),C(s(n),k,y)],le(x,y),
  cases(le(x,y),eq(k,0),same,grow))
export const rowGrows=(n,k,x,y,p,g)=>apply('nat_choose_le_succ',[n,k,x,y],[p,g])
const base=fromEq(x,y,sameChoose(n,k,x,y,'hyp',chooseRow(add(n,0),n,k,y,'ring')))
const shift=add(n,m)
const advance=readChoose(shift,k,z,trans(x,z,y,atChoose(shift,k,t=>le(x,t),z),
  rowGrows(shift,k,z,y,'hyp',chooseRow(add(n,s(m)),s(shift),k,y,'ring'))))
lemma('choose_row_offset',[n,k,x],[C(n,k,x)],all(m,chooseAt(shift,k,t=>le(x,t))),
  induct(m,gen(y,intro(base)),gen(y,intro(advance))))
export const shiftRow=(n,k,x,m,y,h,d)=>{
  const [i,u]=vars('offset value')
  return invoke([i,u],[C(add(n,i),k,u)],le(x,u),[m,y],[d],apply('choose_row_offset',[n,k,x],[h]))
}
lemma('nat_choose_le_add',[n,m,k,x,y],[C(n,k,x),C(shift,k,y)],le(x,y),shiftRow(n,k,x,m,y))
lemma('nat_choose_le_choose',[n,m,k],[le(n,m)],every([x,y],impl(C(n,k,x),C(m,k,y),le(x,y))),
  gens([x,y],intros(2,gap(i,n,m,shiftRow(n,k,x,i,y,'hyp',chooseRow(m,add(n,i),k,y,sym()))))))

// Positivity of the preceding entry makes an interior step strict.
const iBound=unsucc(i,n,change(t=>le(t,s(n)),k,s(i),'hyp','hyp'))
const increase=readChoose(n,i,u,convert(s(x),y,s(add(0,x)),add(u,x),
  plusLt(0,u,x,x,choosePos(n,i,u,iBound),refl(x)),'ring',sym(total)))
lemma('choose_row_strict',[n,k,x,y],[lt(0,k),le(k,s(n)),C(n,k,x),C(s(n),k,y)],lt(x,y),
  obtain(i,rise,posPred(k),increase))
const short=unsucc(k,m,change(t=>lt(k,t),n,s(m),'hyp','hyp'))
const jump=apply('choose_row_strict',[m,k,x,y],['hyp',weaken(k,s(m),
  change(t=>lt(k,t),n,s(m),'hyp','hyp')),'hyp',chooseRow(n,s(m),k,y,'hyp')])
lemma('choose_interior',[n,k,y],[lt(0,k),lt(k,n),C(n,k,y)],lt(1,y),
  obtain(m,eq(n,s(m)),posPred(n,ltLe(0,k,n,'hyp',weaken(k,n))),
    readChoose(m,k,x,leLt(1,x,y,choosePos(m,k,x,short),jump))))
const isOne=chooseAt(n,k,t=>eq(t,1))
const one=atChoose(n,k,t=>eq(t,1),y)
const noLarge=notLt(k,n,intro(readChoose(n,k,y,mp(eq(1,y),
  ne(1,y,apply('choose_interior',[n,k,y],[pos(k)])),sym(one)))))
const noSmall=notLt(n,k,intro(readChoose(n,k,y,mp(eq(1,0),['nz',0],via(y,sym(one),outside(n,k,y))))))
const edges=cases(eq(y,1),eq(k,0),firstChoose(n,y,chooseCol(n,k,0,y,'hyp')),
  lastChoose(n,y,chooseCol(n,k,n,y,sym(mp(neg(eq(k,0)),'hyp')))))
lemma('nat_choose_eq_one_iff',[n,k],[],iff(isOne,either(eq(k,0),eq(n,k))),
  both(intro(intro(eqLE(n,k,noLarge,noSmall))),intro(gen(y,intro(edges)))))
