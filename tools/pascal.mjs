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

// Pascal's rule first on the interior k < n, then on the diagonal
// and the zero region. No division and no nonzero convention are needed.
const [n,k,r,x,y,z,p,q,t,i,j,u,w]=vars('row column offset left right value numerator first second i j u w')
const a=s(k),b=s(r),total=add(x,y)
const gapAt=eq(add(a,r),n)
const sum=()=>via(add(a,r),'ring','hyp')
const full=via(s(add(a,r)),'ring',congr(i,s(i),add(a,r),n))
const big=mul(a,q),small=mul(b,t),l=mul(mul(q,small),x),h=mul(mul(big,t),y)
const lawL=chooseProd(n,k,x,b,p,q,small,'hyp',sum(),'hyp','hyp',stepFact(r,t))
const lawR=chooseProd(n,a,y,r,p,big,t,'hyp','hyp','hyp',stepFact(k,q))
const whole=via(add(mul(a,l),mul(b,h)),'ring',add(mul(a,p),mul(b,p)),
  rw(l,p,lawL,rw(h,p,lawR)),rw(n,add(a,r),sym()))
const internal=makeChoose(s(n),a,total,b,mul(s(n),p),big,small,full,
  stepFact(n,p),stepFact(k,q),stepFact(r,t),whole)
lemma('choose_inner_step',[n,k,r,x,y],[gapAt,C(n,k,x),C(n,a,y)],C(s(n),a,total),
  readFact(n,p,readFact(k,q,readFact(r,t,internal))))
const diagonal=chooseValue(s(n),a,1,total,
  sym(rw(x,1,lastChoose(k,x,chooseRow(n,k,k,x,'hyp')),
    rw(y,0,outside(n,a,y,change(t=>lt(t,a),k,n,sym(),refl(a)))))),
  chooseRow(s(k),s(n),a,1,congr(i,s(i),k,n,sym()),use('choose_last',a)))
const excluded=chooseValue(s(n),a,0,total,sym(rw(x,0,outside(n,k,x),
  rw(y,0,outside(n,a,y,ltLe(n,k,a,'hyp',use('le_succ',k)))))),
  apply('choose_empty',[s(n),a],[succLe(s(n),k)]))
const inside=obtain(r,gapAt,strict(k,n,notLt(n,k),intro(mp(eq(n,k),'hyp',sym()))),
  apply('choose_inner_step',[n,k,r,x,y]))
lemma('choose_pascal',[n,k,x,y],[C(n,k,x),C(n,a,y)],C(s(n),a,total),
  cases(C(s(n),a,total),lt(n,k),excluded,cases(C(s(n),a,total),eq(n,k),diagonal,inside)))
export const pascal=(n,k,x,y,d,e)=>apply('choose_pascal',[n,k,x,y],[d,e])
const existsAt=(n,k)=>ex(z,C(n,k,z))
const leftmost=n=>witness(1,chooseCol(n,0,k,1,sym(),use('choose_first',n)))
const start=gen(k,cases(existsAt(0,k),eq(k,0),leftmost(0),
  witness(0,apply('choose_empty',[0,k],[pos(k)]))))
const fromRow=(m,v,d)=>obtain(v,C(n,m,v),spec(i,existsAt(n,i),m),d)
const built=fromRow(j,x,fromRow(s(j),y,witness(total,
  chooseCol(s(n),s(j),k,total,sym(),pascal(n,j,x,y)))))
const advance=gen(k,cases(existsAt(s(n),k),eq(k,0),leftmost(s(n)),obtain(j,eq(k,s(j)),prev(k),built)))
lemma('choose_total',[],[],every([n,k],existsAt(n,k)),induct(n,start,advance))
export const readChoose=(n,k,z,d)=>obtain(z,C(n,k,z),use('choose_total',n,k),d)
lemma('nat_choose_succ_succ',[n,k,z,x,y],[C(s(n),a,z),C(n,k,x),C(n,a,y)],eq(z,total),
  sameChoose(s(n),a,z,total,'hyp',pascal(n,k,x,y)))
export const stepChoose=(n,k,z,x,y,h,d,e)=>apply('nat_choose_succ_succ',[n,k,z,x,y],[h,d,e])
export const nextCol=(n,k,x,d)=>chooseCol(n,inc(k),s(k),x,'ring',d)
export const nextRow=(n,k,x,d)=>chooseRow(inc(n),s(n),k,x,'ring',d)
lemma('nat_choose_succ_succ_prime',[n,k,z,x,y],[C(inc(n),inc(k),z),C(n,k,x),C(n,inc(k),y)],eq(z,total),
  stepChoose(n,k,z,x,y,nextCol(s(n),k,z,nextRow(n,inc(k),z)),'hyp',nextCol(n,k,y)))
export const previous=(n,u,h,d)=>via(add(1,u),'ring',subEq(n,1,u,h,d))
const backK=(n,z)=>chooseCol(n,k,s(u),z,sym(previous(k,u)))
const backN=(k,z)=>chooseRow(n,s(w),k,z,sym(previous(n,w)))
lemma('nat_choose_succ_left',[n,k],[lt(0,k)],
  every([z,u,x,y],impl(C(inc(n),k,z),sub(k,1,u),C(n,u,x),C(n,k,y),eq(z,total))),
  gens([z,u,x,y],intros(4,stepChoose(n,u,z,x,y,nextRow(n,s(u),z,backK(inc(n),z)),'hyp',backK(n,y)))))
lemma('nat_choose_succ_right',[n,k],[lt(0,n)],
  every([z,w,x,u,y],impl(C(n,inc(k),z),sub(n,1,w),C(w,k,x),sub(n,1,u),C(u,inc(k),y),eq(z,total))),
  gens([z,w,x,u,y],intros(5,stepChoose(w,k,z,x,y,nextCol(s(w),k,z,backN(inc(k),z)),'hyp',
    chooseRow(u,w,a,y,apply('sub_unique',[n,1,u,w]),nextCol(u,k,y))))))
lemma('nat_choose_eq_choose_pred_add',[n,k],[lt(0,n),lt(0,k)],
  every([z,w,u,x,r,y],impl(C(n,k,z),sub(n,1,w),sub(k,1,u),C(w,u,x),sub(n,1,r),C(r,k,y),eq(z,total))),
  gens([z,w,u,x,r,y],intros(6,stepChoose(w,u,z,x,y,
    chooseCol(s(w),k,s(u),z,sym(previous(k,u)),backN(k,z)),'hyp',
    chooseRow(r,w,s(u),y,apply('sub_unique',[n,1,r,w]),backK(r,y))))))

const vanishes=chooseAt(n,k,t=>eq(t,0))
const outsideAll=apply('nat_choose_eq_zero_of_lt',[n,k])
const nonzero=readChoose(n,k,z,mp(eq(0,z),ne(0,z,choosePos(n,k,z)),
  sym(atChoose(n,k,t=>eq(t,0),z))))
lemma('nat_choose_ne_zero',[n,k],[le(k,n)],neg(vanishes),intro(nonzero))
lemma('nat_choose_eq_zero_iff',[n,k],[],iff(vanishes,lt(n,k)),
  both(intro(notLe(k,n,intro(nonzero))),intro(outsideAll)))
lemma('nat_choose_ne_zero_iff',[n,k],[],iff(neg(vanishes),le(k,n)),
  both(intro(notLt(n,k,intro(mp(vanishes,'hyp',outsideAll)))),intro(apply('nat_choose_ne_zero',[n,k]))))
