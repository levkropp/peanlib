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

// Extend the beta table at i+2 from the two preceding entries.
// The same code always contains both 0 and 1, even when n = 0.
const [a,b,c,d,n,x,y,z,u,w,i,j,k,p,q,r,t,h,l,m]=vars(
  'code stride newCode newStride n left right result u w i j k p q r t h l m')
const S=cells(a,b),T=cells(c,d)
const next=(S,i,u,w)=>S(s(s(i)),add(u,w))
const pairs=(S,n)=>every([i,u,w],impl(lt(s(i),n),S(i,u),S(s(i),w),next(S,i,u,w)))
const fs=(S,n,z)=>[S(0,0),S(1,1),pairs(S,n),S(n,z)]
const open=(n,z,d,f='hyp')=>obtainAll([a,b],conj(...fs(S,n,z)),f,unpack(fs(S,n,z),'hyp',d))
const applyAt=(n,i,u,w,g,e,f)=>invoke([j,p,q],
  [lt(s(j),n),S(j,p),S(s(j),q)],next(S,j,p,q),[i,u,w],[g,e,f])
const prefix=(n,z,lim,e)=>witnesses([a,b],pack('hyp','hyp',gens([i,u,w],
  intros(3,applyAt(lim,i,u,w,ltLe(s(i),n,lim,'hyp',e)))),'hyp'))
const read=(n,x,d)=>obtain(x,S(n,x),readEntry(a,b,n),d)
const cell0=both(witness(1),witness(2)),cell1=both(witness(1),witness(1))
const base=(n,end,leq)=>witnesses([4,1],pack(cell0,cell1,
  gens([i,u,w],intros(3,absurd(conflict(s(i),n,'hyp',leq)))),end))
lemma('fib_start_zero',[],[],F(0,0),base(0,cell0,zero(s(i))))
lemma('fib_start_one',[],[],F(1,1),base(1,cell1,posSucc(i)))
lemma('nat_fib_zero',[z],[F(0,z)],eq(z,0),open(0,z,sameEntry(a,b,0,z,0)))
lemma('nat_fib_one',[z],[F(1,z)],eq(z,1),open(1,z,sameEntry(a,b,1,z,1)))
export const fibZero=(z,h)=>apply('nat_fib_zero',[z],[h])
export const fibOne=(z,h)=>apply('nat_fib_one',[z],[h])

const one=s(n),two=s(one)
const copy=(i,v,p,h)=>copyEntry(a,b,c,d,two,i,v,p,h)
const up=use('le_succ',n)
const atOld=ltLe(n,one,two,refl(one),use('le_succ',one))
const first=sameEntry(c,d,n,x,u,copy(n,x,atOld),change(t=>T(t,u),i,n,'hyp','hyp'))
const second=sameEntry(c,d,one,y,w,copy(one,y,refl(two)),change(t=>T(s(t),w),i,n,'hyp','hyp'))
const last=change(t=>next(T,t,u,w),n,i,sym(),change(t=>next(T,n,t,w),x,u,first,
  change(t=>next(T,n,x,t),y,w,second,'hyp')))
const onOld=readBack(a,b,c,d,two,i,u,'hyp',weaken(s(i),two))
const onNext=readBack(a,b,c,d,two,s(i),w)
const oldIndex=succLe(s(i),n,strict(i,n,unsucc(i,n,unsucc(s(i),one))))
const old=have(lt(s(i),one),oldIndex,copy(s(s(i)),add(u,w),succLe(s(s(i)),one),
  applyAt(one,i,u,w,'hyp',onOld,onNext)))
const extended=gens([i,u,w],intros(3,cases(next(T,i,u,w),eq(i,n),last,old)))
const table=witnesses([c,d],pack(copy(0,0,posSucc(one)),copy(1,1,succLe(1,one,posSucc(n))),extended,'hyp'))
const advance=witness(x,both(prefix(n,x,one,up),appendCode(a,b,two,add(x,y),c,d,table)))
lemma('fib_extend',[n,y],[F(one,y)],ex(x,and(F(n,x),F(two,add(x,y)))),
  open(one,y,read(n,x,advance)))
const firstStep=obtain(y,F(one,y),'hyp',obtain(x,and(F(n,x),F(two,add(x,y))),
  apply('fib_extend',[n,y]),witness(add(x,y),right(F(n,x)))))
lemma('fib_positive_total',[],[],all(n,ex(z,F(one,z))),
  induct(n,witness(1,use('fib_start_one')),firstStep))
lemma('fib_total',[],[],all(n,ex(z,F(n,z))),
  induct(n,witness(0,use('fib_start_zero')),use('fib_positive_total',n)))
export const readFib=(n,x,d)=>obtain(x,F(n,x),use('fib_total',n),d)

const peelParts=(n,z,x,y)=>[F(n,x),F(s(n),y),eq(z,add(x,y))]
const lastPair=sameEntry(a,b,two,z,add(x,y),'hyp',applyAt(two,n,x,y,refl(two)))
const getPair=read(n,x,read(one,y,witnesses([x,y],pack(prefix(n,x,two,weaken(n,two,atOld)),
  prefix(one,y,two,use('le_succ',one)),lastPair))))
lemma('fib_peel',[n,z],[F(two,z)],exists([x,y],conj(...peelParts(n,z,x,y))),open(two,z,getPair))
export const peelFib=(n,z,x,y,d,h)=>obtainAll([x,y],conj(...peelParts(n,z,x,y)),
  apply('fib_peel',[n,z],[h]),unpack(peelParts(n,z,x,y),'hyp',d))

const single=n=>every([k,h],impl(F(n,k),F(n,h),eq(k,h)))
const uniq=d=>gens([l,m],intros(2,d))
const index=invoke([p,q],[F(n,p),F(n,q)],eq(p,q),[x,u],[],left(single(one)))
const later=invoke([p,q],[F(one,p),F(one,q)],eq(p,q),[y,w],[],right(single(n)))
const bothSame=via(add(x,y),'hyp',add(u,w),rw(x,u,index,rw(y,w,later)),sym())
const after=uniq(peelFib(n,l,x,y,peelFib(n,m,u,w,bothSame)))
lemma('fib_unique_pair',[],[],all(n,and(single(n),single(one))),
  induct(n,both(uniq(via(0,fibZero(l),sym(fibZero(m)))),uniq(via(1,fibOne(l),sym(fibOne(m))))),
    both(right(single(n)),after)))
lemma('fib_unique',[n],[],single(n),left(single(one),use('fib_unique_pair',n)))
export const sameFib=(n,x,y,d,e)=>ap(use('fib_unique',n,x,y),[F(n,x),d],[F(n,y),e])
const extend=apply('fib_extend',[n,y])
const nextVal=change(t=>F(two,add(t,y)),u,x,sameFib(n,u,x,left(F(two,add(u,y)))),right(F(n,u)))
lemma('fib_step',[n,x,y],[F(n,x),F(one,y)],F(two,add(x,y)),
  obtain(u,and(F(n,u),F(two,add(u,y))),extend,nextVal))
export const fibStep=(n,x,y,p,q)=>apply('fib_step',[n,x,y],[p,q])
lemma('fib_at_step',[n,x,y,z],[F(n,x),F(one,y),F(two,z)],eq(z,add(x,y)),
  sameFib(two,z,add(x,y),'hyp',fibStep(n,x,y)))
export const fibSum=(n,x,y,z,h,p,d)=>apply('fib_at_step',[n,x,y,z],[h,p,d])
export const setFib=(n,m,x,e,h='hyp')=>change(t=>F(t,x),n,m,e,h)
export const fibValue=(n,x,y,e,h='hyp')=>change(t=>F(n,t),x,y,e,h)
lemma('nat_fib_two',[z],[F(2,z)],eq(z,1),via(add(0,1),
  fibSum(0,0,1,z,use('fib_start_zero'),use('fib_start_one')),'ring'))
