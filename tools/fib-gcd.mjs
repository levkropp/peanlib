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
import {addFib} from './fib-add.mjs'
import {division as D} from './graphs.mjs'
import {readDiv} from './division.mjs'

// Euclid's algorithm for Fibonacci values runs on their indices.
const [a,b,c,d,x,y,z,w,u,g,h,p,q,t,r,k,i,j,l,m,v1,v2]=vars(
  'a b c d x y z w u gcd other p q intermediate remainder bound i j l m v1 v2')
const product=mul(b,c)
const reduce=cancelCoprime(d,b,c,'hyp',apply('nat_coprime_of_dvd_left',[d,a,c]))
lemma('gcd_mul_coprime_factor',[a,b,c,g],[C(a,c),G(a,b,g)],G(a,product,g),
  pack(ga(a,b,g),mulDivides(g,b,c,gb(a,b,g)),gen(d,intros(2,intoG(a,b,g,d,'hyp',reduce)))))
const shift=(x,y,z,g,d,p)=>flipG(z,x,g,gTransfer(x,y,z,g,d,flipG(x,y,g,p)))
const addIndex=add(b,a)
const y0=fibZero(y,setFib(b,0,y,'hyp'))
const zAtA=setFib(addIndex,a,z,rw(b,0,'hyp'))
const z0=sameFib(a,z,x,zAtA)
const trivial=witnesses([1,0],rw(y,0,y0,rw(z,x,z0)))
const total=add(mul(x,r),mul(w,y))
const added=addFib(a,p,x,w,r,y,'hyp','hyp','hyp',setFib(b,s(p),y,'hyp'))
const agrees=sameFib(s(add(a,p)),z,total,setFib(addIndex,s(add(a,p)),z,rw(b,s(p),'hyp')),added)
const congruent=witnesses([r,0],rw(z,total,agrees))
const scaled=apply('gcd_mul_coprime_factor',[x,y,w,g],[fibCoprime(a,x,w)])
const addStep=obtain(p,eq(b,s(p)),prev(b),readFib(p,r,readFib(s(a),w,
  shift(x,mul(y,w),z,g,congruent,scaled))))
lemma('fib_gcd_add',[a,b,x,y,z,g],[F(a,x),F(b,y),F(addIndex,z),G(x,y,g)],G(x,z,g),
  cases(G(x,z,g),eq(b,0),shift(x,y,z,g,trivial),addStep))
const gcdBefore=change(t=>G(t,y,g),u,x,sameFib(a,u,x),'hyp')
const encoded=n=>[F(a,x),F(n,z),G(x,z,h),F(a,u),F(b,y),G(u,y,g)]
lemma('nat_gcd_fib_add_self',[a,b,x,z,h,u,y,g],encoded(addIndex),eq(h,g),
  sameG(x,z,h,g,'hyp',apply('fib_gcd_add',[a,b,x,y,z,g],['hyp','hyp','hyp',gcdBefore])))

const index=c=>add(b,mul(c,a))
const start=change(t=>G(x,t,g),y,z,sameFib(b,y,z,'hyp',setFib(index(0),b,z,'ring')),'hyp')
const ih=atFib(index(c),t=>G(x,t,g),w)
const advance=readFib(index(c),w,apply('fib_gcd_add',[a,index(c),x,w,z,g],
  ['hyp','hyp',setFib(index(s(c)),add(index(c),a),z,'ring'),ih]))
lemma('fib_gcd_add_mul',[a,b,x,y,g],[F(a,x),F(b,y),G(x,y,g)],
  all(c,fibAt(index(c),t=>G(x,t,g))),induct(c,gen(z,intro(start)),gen(z,intro(advance))))
const transfer=(a,b,c,x,y,z,g,h,d,p,e)=>{
  const [i,w]=vars('index term')
  return invoke([i,w],[F(add(b,mul(i,a)),w)],G(x,w,g),[c,z],[p],apply('fib_gcd_add_mul',[a,b,x,y,g],[h,d,e]))
}
lemma('nat_gcd_fib_add_mul_self',[a,b,c,x,z,h,u,y,g],encoded(index(c)),eq(h,g),
  sameG(x,z,h,g,'hyp',transfer(a,b,c,x,y,z,g,'hyp','hyp','hyp',gcdBefore)))

// Induct on a strict bound for the first input. If a>0 and b=a*q+r,
// apply the induction hypothesis to (r,a), then add q copies of a.
const hs=(a,b,g,z,x,y)=>[G(a,b,g),F(g,z),F(a,x),F(b,y)]
const bounded=k=>every([a,b,g,z,x,y],impl(lt(a,k),...hs(a,b,g,z,x,y),G(x,y,z)))
const build=d=>gens([a,b,g,z,x,y],intros(5,d))
const gAt0=change(t=>G(t,b,g),a,0,'hyp','hyp')
const bg=sameG(0,b,b,g,use('gcd_zero_left',b),gAt0)
const at0=sameFib(b,y,z,'hyp',setFib(g,b,z,sym(bg)))
const base=change(t=>G(t,y,z),0,x,sym(fibZero(x,setFib(a,0,x,'hyp'))),
  change(t=>G(0,y,t),y,z,at0,use('gcd_zero_left',y)))
const euclid=witnesses([0,q],via(b,'ring',add(mul(a,q),r),sym(),'ring'))
const first=gTransfer(a,b,r,g,euclid,flipG(a,b,g))
const prevBound=ltLe(r,a,k,'hyp',unsucc(a,k))
const recursive=invoke([i,j,l,m,v1,v2],[lt(i,k),...hs(i,j,l,m,v1,v2)],G(v1,v2,m),
  [r,a,g,z,t,x],[prevBound,first])
const input=setFib(b,add(r,mul(q,a)),y,via(add(mul(a,q),r),sym(),'ring'))
const divisionStep=readFib(r,t,transfer(a,r,q,x,t,y,z,'hyp','hyp',input,flipG(t,x,z,recursive)))
const divide=obtainAll([q,r],D(b,a,q,r),apply('division_total',[b,a],[pos(a)]),
  readDiv(b,a,q,r,divisionStep))
lemma('fib_gcd_bounded',[],[],all(k,bounded(k)),
  induct(k,build(absurd(conflict(a,0,'hyp',zero(a)))),build(cases(G(x,y,z),eq(a,0),base,divide))))
const theorem=ap(use('fib_gcd_bounded',s(a),a,b,g,z,x,y),[lt(a,s(a)),refl(s(a))],
  ...hs(a,b,g,z,x,y).map(p=>[p]))
lemma('nat_fib_gcd',[a,b,g,z,x,y,h],[...hs(a,b,g,z,x,y),G(x,y,h)],eq(z,h),
  sameG(x,y,z,h,theorem))
