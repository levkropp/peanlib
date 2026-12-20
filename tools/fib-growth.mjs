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

const [n,k,x,y,z,u,w,d,p,q,t]=vars('index offset value next result u w divisor p q t')
const third=(n,x,y,z,h,g)=>fibValue(s(s(n)),add(x,y),z,'ring',fibStep(n,x,y,h,g))
const five=have(F(1,1),use('fib_start_one'),have(F(2,1),third(0,0,1,1,use('fib_start_zero')),
  have(F(3,2),third(1,1,1,2),have(F(4,3),third(2,1,2,3),third(3,2,3,5)))))
lemma('fib_at_five',[],[],F(5,5),five)
const a=add(5,k),a0=add(5,0),next=add(5,s(k))
const start=gen(x,intro(fromEq(a0,x,via(5,'ring',
  sameFib(5,5,x,use('fib_at_five'),setFib(a0,5,x,'ring'))))))
const oldEnough=trans(2,5,a,witness(3),witness(k))
const rise=readFib(a,y,convert(next,x,s(a),x,leLt(a,y,x,atFib(a,t=>le(a,t),y),
  fibNextLt(a,y,x,oldEnough,'hyp',setFib(next,s(a),x,'ring')))))
lemma('fib_after_five',[],[],all(k,fibAt(a,t=>le(a,t))),induct(k,start,gen(x,intro(rise))))
const past=ap(use('fib_after_five',k,x),[F(a,x),setFib(n,a,x,sym())])
lemma('nat_le_fib_self',[n],[le(5,n)],fibAt(n,t=>le(n,t)),
  gen(x,intro(gap(k,5,n,change(t=>le(t,x),a,n,'hyp',past)))))

const ih=atFib(n,t=>le(n,inc(t)),y)
const base=trans(n,1,x,'hyp',fibPos(s(n),x,posSucc(n)))
const climb=readFib(n,y,trans(n,inc(y),x,ih,
  change(t=>le(t,x),s(y),inc(y),'ring',fibNextLt(n,y,x,notLe(n,1)))))
const bound=cases(le(n,x),le(n,1),base,climb)
lemma('nat_le_fib_add_one',[],[],all(n,fibAt(n,t=>le(n,inc(t)))),
  induct(n,gen(x,intro(zero(inc(x)))),
    gen(x,intro(change(t=>le(s(n),t),s(x),inc(x),'ring',succLe(n,x,bound))))))

// A common divisor of two neighbors also divides the preceding pair.
const neighbors=n=>every([x,y],impl(F(n,x),F(s(n),y),C(x,y)))
const initially=gens([x,y],intros(2,change(t=>C(x,t),1,y,sym(fibOne(y)),
  gen(d,intros(2,apply('dvd_one',[d]))))))
const carry=invoke([p,q],[F(n,p),F(s(n),q)],C(p,q),[u,x])
const modStep=witnesses([1,0],via(add(u,x),'ring',y,sym(fibSum(n,u,x,y)),'ring'))
const after=gens([x,y],intros(2,readFib(n,u,flipC(y,x,moveC(x,u,y,modStep,carry)))))
lemma('fib_coprime_next',[],[],all(n,neighbors(n)),induct(n,initially,after))
export const fibCoprime=(n,x,y,h,g)=>ap(use('fib_coprime_next',n,x,y),[F(n,x),h],[F(s(n),y),g])
lemma('nat_fib_coprime_fib_succ',[n,x,y],[F(n,x),F(inc(n),y)],C(x,y),
  fibCoprime(n,x,y,'hyp',plusOne(n,y)))
