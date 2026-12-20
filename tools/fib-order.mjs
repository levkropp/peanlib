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

const [n,m,k,x,y,z,u,w,p,q,t,d]=vars('n m k value next result u w p q t difference')
const inc=n=>add(n,1),step=n=>add(n,2)
export const plusOne=(n,x,h)=>setFib(inc(n),s(n),x,'ring',h)
export const plusTwo=(n,x,h)=>setFib(step(n),s(s(n)),x,'ring',h)
export const fibAt=(n,f)=>{
  const x=v('fib')
  return all(x,imp(F(n,x),f(x)))
}
export const atFib=(n,f,x,h,d='hyp')=>{
  const t=v('fib')
  return invoke([t],[F(n,t)],f(t),[x],[h],d)
}
const twice=fibSum(n,x,y,z,'hyp',plusOne(n,y),plusTwo(n,z))
lemma('nat_fib_add_two',[n,z,x,y],[F(step(n),z),F(n,x),F(inc(n),y)],eq(z,add(x,y)),twice)
const earlier=via(add(1,k),'ring',subEq(n,1,k,pos(n)))
const now=setFib(n,s(k),y,sym(earlier))
const after=setFib(inc(n),s(s(k)),z,via(s(n),'ring',congr(t,s(t),n,s(k),sym(earlier))))
lemma('nat_fib_add_one',[n],[neg(eq(n,0))],
  every([z,k,x,y],impl(F(inc(n),z),sub(n,1,k),F(k,x),F(n,y),eq(z,add(x,y)))),
  gens([z,k,x,y],intros(4,fibSum(k,x,y,z,'hyp',now,after))))
lemma('nat_fib_add_two_sub_fib_add_one',[n,z,y,d,x],
  [F(step(n),z),F(inc(n),y),sub(z,y,d),F(n,x)],eq(d,x),
  apply('add_sub_cancel',[x,y,d],[change(t=>sub(t,y,d),z,add(x,y),twice,'hyp')]))

const before=(n,k,x,y,u)=>fibSum(k,u,x,y,'hyp',setFib(n,s(k),x,'hyp'),
  setFib(s(n),s(s(k)),y,congr(t,s(t),n,s(k))))
const gapProof=before(n,k,x,y,u)
const less=readFib(k,u,witness(u,via(add(u,x),'ring',sym(gapProof))))
lemma('fib_le_next',[n,x,y],[F(n,x),F(s(n),y)],le(x,y),cases(le(x,y),eq(n,0),
  change(t=>le(t,y),0,x,sym(fibZero(x,setFib(n,0,x,'hyp'))),zero(y)),obtain(k,eq(n,s(k)),prev(n),less)))
export const fibLE=(n,x,y,g,h)=>apply('fib_le_next',[n,x,y],[g,h])
lemma('nat_fib_le_fib_succ',[n,x,y],[F(n,x),F(inc(n),y)],le(x,y),fibLE(n,x,y,'hyp',plusOne(n,y)))

const ih=atFib(s(n),t=>lt(0,t),y)
const initial=change(t=>lt(0,t),1,x,sym(fibOne(x)),refl(1))
lemma('fib_succ_positive',[],[],all(n,fibAt(s(n),t=>lt(0,t))),
  induct(n,gen(x,intro(initial)),gen(x,intro(readFib(s(n),y,ltLe(0,y,x,ih,fibLE(s(n),y,x)))))))
lemma('fib_positive',[n,x],[lt(0,n),F(n,x)],lt(0,x),
  obtain(k,eq(n,s(k)),posPred(n),mp(F(s(k),x),use('fib_succ_positive',k,x),setFib(n,s(k),x,'hyp'))))
export const fibPos=(n,x,h,d)=>apply('fib_positive',[n,x],[h,d])
const low=fibAt(n,t=>eq(t,0)),high=fibAt(n,t=>lt(0,t))
const ifZero=fibZero(x,setFib(n,0,x,'hyp'))
const deny=readFib(n,x,mp(eq(0,x),ne(0,x,fibPos(n,x,pos(n))),sym(atFib(n,t=>eq(t,0),x))))
lemma('nat_fib_eq_zero',[n],[],iff(low,eq(n,0)),
  both(intro(['dne',intro(deny)]),intro(gen(x,intro(ifZero)))))
const exclude=readFib(n,x,mp(eq(0,x),ne(0,x,atFib(n,t=>lt(0,t),x)),sym(ifZero)))
lemma('nat_fib_pos',[n],[],iff(high,lt(0,n)),
  both(intro(pos(n,intro(exclude))),intro(gen(x,intro(fibPos(n,x))))))

const kpos=unsucc(1,k,change(t=>le(2,t),n,s(k),'hyp','hyp'))
const strictGap=readFib(k,u,convert(s(x),y,s(add(0,x)),add(u,x),
  plusLt(0,u,x,x,fibPos(k,u,kpos),refl(x)),'ring',sym(gapProof)))
lemma('fib_next_strict',[n,x,y],[le(2,n),F(n,x),F(s(n),y)],lt(x,y),
  obtain(k,eq(n,s(k)),posPred(n,weaken(1,n)),strictGap))
export const fibNextLt=(n,x,y,h,p,q)=>apply('fib_next_strict',[n,x,y],[h,p,q])
lemma('nat_fib_lt_fib_succ',[n],[le(2,n)],every([x,y],impl(F(n,x),F(inc(n),y),lt(x,y))),
  gens([x,y],intros(2,fibNextLt(n,x,y,'hyp','hyp',plusOne(n,y)))))

const nk=add(n,k),init=fromEq(x,y,sameFib(n,x,y,'hyp',setFib(add(n,0),n,y,'ring')))
const grow=readFib(nk,w,trans(x,w,y,atFib(nk,t=>le(x,t),w),
  fibLE(nk,w,y,'hyp',setFib(add(n,s(k)),s(nk),y,'ring'))))
lemma('fib_offset',[n,x],[F(n,x)],all(k,fibAt(nk,t=>le(x,t))),
  induct(k,gen(y,intro(init)),gen(y,intro(grow))))
const stepBy=invoke([p,q],[F(add(n,p),q)],le(x,q),[k,y],[setFib(m,nk,y,sym())],apply('fib_offset',[n,x]))
lemma('fib_monotone',[n,m,x,y],[le(n,m),F(n,x),F(m,y)],le(x,y),gap(k,n,m,stepBy))
export const fibMono=(n,m,x,y,h,p,q)=>apply('fib_monotone',[n,m,x,y],[h,p,q])
const unequal=every([x,y],impl(F(n,x),F(m,y),lt(x,y)))
const byMono=notLe(m,n,intro(readFib(n,x,readFib(m,y,conflict(x,y,
  invoke([p,q],[F(n,p),F(m,q)],lt(p,q),[x,y]),fibMono(m,n,y,x))))))
const forwardLt=readFib(s(n),z,ltLe(x,z,y,fibNextLt(n,x,z),fibMono(s(n),m,z,y)))
lemma('nat_fib_lt_fib',[n],[le(2,n)],all(m,iff(unequal,lt(n,m))),
  gen(m,both(intro(byMono),intro(gens([x,y],intros(2,forwardLt))))))
