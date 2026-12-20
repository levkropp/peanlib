import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {fib as F,sub,coprime as C,gcd as G,modEq as M} from './graphs.mjs'
import {cells,either,divides as dvd} from './sequence.mjs'
import {readEntry,sameEntry} from './entry.mjs'
import {appendCode,copyEntry} from './append.mjs'
import {readBack} from './tabulate.mjs'
import {pos,iff,forward,reverse,contradict} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {fibZero,fibOne,readFib,peelFib,sameFib,fibStep,fibSum,setFib,fibValue} from './fibonacci.mjs'
import {plusOne,plusTwo,fibAt,atFib,fibLE,fibPos,fibNextLt,fibMono} from './fib-order.mjs'
import {flipC,moveC} from './coprime.mjs'
import {ga,gb,intoG,sameG,flipG,gTransfer,useG} from './euclid.mjs'
import {mulDivides,cancelCoprime} from './scaling.mjs'
import {inc,readSub} from './log-division.mjs'
import {fibCoprime} from './fib-growth.mjs'
import {addRightCan} from './divisibility.mjs'

// Prove the addition law for two consecutive values at once.
const [a,b,x,y,u,w,z,r,t,p,q,i,j,k,l]=vars('a b a0 a1 b0 b1 value r t p q i j k l')
const dot=(x,y,u,w)=>add(mul(x,u),mul(y,w))
const n=b=>s(add(a,b))
const pair=(b,u,w)=>and(F(n(b),dot(x,y,u,w)),F(s(n(b)),dot(x,y,w,add(u,w))))
const init=()=>sym(rw(u,0,fibZero(u),rw(w,1,fibOne(w))))
const start=both(fibValue(n(0),y,dot(x,y,u,w),init(),setFib(s(a),n(0),y,'ring')),
  fibValue(s(n(0)),add(x,y),dot(x,y,w,add(u,w)),init(),
    setFib(s(s(a)),s(n(0)),add(x,y),'ring',fibStep(a,x,y))))
const d0=dot(x,y,r,u),d1=dot(x,y,u,add(r,u))
const advance=fibStep(n(b),d0,d1,left(F(s(n(b)),d1)),right(F(n(b),d0)))
const nextTerm=fibValue(n(s(b)),d1,dot(x,y,u,w),sym(rw(w,add(r,u),fibSum(b,r,u,w))),
  setFib(s(n(b)),n(s(b)),d1,'ring',right(F(n(b),d0))))
const later=fibValue(s(n(s(b))),add(d0,d1),dot(x,y,w,add(u,w)),
  sym(rw(w,add(r,u),fibSum(b,r,u,w))),
  setFib(s(s(n(b))),s(n(s(b))),add(d0,d1),'ring',advance))
const withPrior=readFib(b,r,have(pair(b,r,u),
  invoke([p,q],[F(b,p),F(s(b),q)],pair(b,p,q),[r,u]),both(nextTerm,later)))
const step=d=>gens([u,w],intros(2,d))
lemma('fib_add_pair',[a,x,y],[F(a,x),F(s(a),y)],
  every([b,u,w],impl(F(b,u),F(s(b),w),pair(b,u,w))),
  induct(b,step(start),step(withPrior)))
export const addition=(a,b,x,y,u,w,h,g,d,e)=>{
  const [i,p,q]=vars('index current next')
  return invoke([i,p,q],[F(i,p),F(s(i),q)],and(
    F(s(add(a,i)),dot(x,y,p,q)),F(s(s(add(a,i))),dot(x,y,q,add(p,q)))),
    [b,u,w],[d,e],apply('fib_add_pair',[a,x,y],[h,g]))
}
export const addFib=(a,b,x,y,u,w,h,g,d,e)=>left(F(s(s(add(a,b))),dot(x,y,w,add(u,w))),
  addition(a,b,x,y,u,w,h,g,d,e))
const addLaw=addFib(a,b,x,y,u,w,'hyp',plusOne(a,y),'hyp',plusOne(b,w))
lemma('nat_fib_add',[a,b,z,x,u,y,w],
  [F(inc(add(a,b)),z),F(a,x),F(b,u),F(inc(a),y),F(inc(b),w)],eq(z,dot(x,y,u,w)),
  sameFib(n(b),z,dot(x,y,u,w),plusOne(add(a,b),z),addLaw))

const twice=mul(2,a),next=add(twice,2)
const fst=dot(x,y,x,y),snd=dot(x,y,y,add(x,y))
const double=addition(a,a,x,y,x,y)
const f1=setFib(n(a),s(twice),fst,'ring',left(F(s(n(a)),snd),double))
const f2=setFib(s(n(a)),s(s(twice)),snd,'ring',right(F(n(a),fst),double))
lemma('fib_double_pair',[a,x,y],[F(a,x),F(s(a),y)],and(F(s(twice),fst),F(s(s(twice)),snd)),both(f1,f2))
const derived=apply('fib_double_pair',[a,x,y],['hyp',plusOne(a,y)])
lemma('nat_fib_two_mul_add_two',[a,z,y,x,w],[F(next,z),F(inc(a),y),F(a,x),F(inc(a),w)],
  eq(z,mul(y,add(mul(2,x),w))),
  via(snd,sameFib(s(s(twice)),z,snd,plusTwo(twice,z),right(F(s(twice),fst),derived)),
    rw(w,y,sameFib(inc(a),w,y))))

const twoY=mul(2,y)
const diff=subEq(twoY,w,r,trans(w,y,twoY,fibLE(a,w,y,'hyp',plusOne(a,y)),witness(y)))
const aligned=rw(w,x,sameFib(a,w,x))
const eqSum=via(add(w,r),sym(aligned),diff)
const tail=via(add(mul(x,twoY),mul(y,y)),'ring',add(mul(x,add(x,r)),mul(y,y)),
  congr(t,add(mul(x,t),mul(y,y)),twoY,add(x,r),sym(eqSum)),'ring')
const reverseStep=sym(fibSum(twice,z,fst,snd,'hyp',left(F(s(s(twice)),snd),derived),
  right(F(s(twice),fst),derived)))
lemma('nat_fib_two_mul',[a,z,x,y,w,r],[F(twice,z),F(a,x),F(inc(a),y),F(a,w),sub(twoY,w,r)],eq(z,mul(x,r)),
  addRightCan(z,mul(x,r),fst,via(snd,reverseStep,tail)))
