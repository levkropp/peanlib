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

const [n,k,j,t,d,x,y,z,w,a,b,c,g,h,u,r,p]=vars(
  'n k j t d x y z w a b c g h u r p')

// Choose k elements and then j of them, or j first and k-j of the rest.
const given=[C(n,k,x),C(k,j,y),C(n,j,z),sub(n,j,t),sub(k,j,d),C(t,d,w)]
const jk=subEq(k,j,d)
const jn=subEq(n,j,t,trans(j,k,n))
const kt=addCan(t,add(d,r),j,via(n,jn,add(k,r),sym(),rw(k,add(j,d),sym(jk))))
const den=triple(c,h,u)
const leftPair=chooseProd(k,j,y,d,b,c,h,'hyp',jk)
const rightPair=chooseProd(t,d,w,r,g,h,u,'hyp',sym(kt))
const lhs=via(triple(triple(c,h,y),u,x),'ring',triple(b,u,x),
  congr(p,triple(p,u,x),triple(c,h,y),b,leftPair),chooseProd(n,k,x,r,a,b,u))
const rhs=via(triple(c,triple(h,u,w),z),'ring',triple(c,g,z),
  congr(p,triple(c,p,z),triple(h,u,w),g,rightPair),chooseProd(n,j,z,t,a,c,g,'hyp',jn))
const clear=mulCancel(mul(x,y),mul(z,w),den,via(a,lhs,sym(rhs)),
  nzProduct(mul(c,h),u,posMul(c,h,factPos(j,c),factPos(d,h)),factPos(r,u)))
const inRange=gap(r,k,n,readFact(n,a,readFact(k,b,readFact(j,c,readFact(t,g,
  readFact(d,h,readFact(r,u,clear)))))))
const growing=notLe(d,t,intro(conflict(n,k,'hyp',convert(k,n,add(j,d),add(j,t),
  plus(j,j,d,t,refl(j)),sym(jk),subEq(n,j,t,notLt(n,j))))))
const zeroLeft=outside(n,k,x,notLe(k,n))
const result=eq(mul(x,y),mul(z,w))
const above=have(lt(n,k),notLe(k,n),cases(result,lt(n,j),
  rw(x,0,zeroLeft,rw(z,0,outside(n,j,z))),rw(x,0,zeroLeft,rw(w,0,outside(t,d,w,growing)))))
lemma('nat_choose_mul',[n,k,j],[le(j,k)],every([x,y,z,t,d,w],impl(...given,result)),
  gens([x,y,z,t,d,w],intros(6,cases(result,le(k,n),inRange,above))))

// A block of size b can be distinguished before choosing the subset.
const ab=mul(a,b)
const dec=previous(b,d,pos(b))
const pred=previous(ab,t,posMul(a,b,pos(a),pos(b)))
const cut=chooseCol(s(t),b,s(d),x,sym(dec),chooseRow(ab,s(t),b,x,sym(pred)))
const marked=raise(t,d,y,x,'hyp',cut)
const cancelB=mulCancel(x,mul(a,y),b,via(mul(x,s(d)),congr(p,mul(x,p),b,s(d),sym(dec)),
  mul(s(t),y),sym(marked),rw(s(t),ab,pred)))
const noBlock=via(0,outside(ab,b,x,change(p=>lt(p,b),0,ab,sym(rw(a,0,'hyp')),pos(b))),rw(a,0,'hyp'))
const select=(n,b)=>[C(n,b,x),sub(n,1,t),sub(b,1,d),C(t,d,y)]
lemma('choose_block',[a,b,x,t,d,y],[neg(eq(b,0)),...select(ab,b)],eq(x,mul(a,y)),
  cases(eq(x,mul(a,y)),eq(a,0),noBlock,cancelB))
const blockResult=(a,n)=>every([x,t,d,y],impl(...select(n,b),eq(x,mul(a,y))))
lemma('nat_choose_mul_right',[a,b],[neg(eq(b,0))],blockResult(a,ab),
  gens([x,t,d,y],intros(4,apply('choose_block',[a,b,x,t,d,y]))))
const enlarged=add(ab,b),amount=mul(inc(a),b)
lemma('nat_choose_mul_add',[a,b],[neg(eq(b,0))],blockResult(inc(a),enlarged),gens([x,t,d,y],
  intros(4,apply('choose_block',[inc(a),b,x,t,d,y],['hyp',chooseRow(enlarged,amount,b,x,'ring'),
    change(p=>sub(p,1,t),enlarged,amount,'ring','hyp')]))))
