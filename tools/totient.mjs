import {vars,v,s,add,eq,lt,le,neg,imp,and,all,every,gen,intro,mp,both,left,right,unpack,gap,
  via,sym,lemma,apply,use,have,invoke,induct,cases} from './calculus.mjs'
import {refl,fromEq,trans,plus,succLe,strict,ltLe,weaken,convert,change} from './order.mjs'
import {coprime as C,totient as T} from './graphs.mjs'
import {pos,iff,reverse} from './divisibility.mjs'
import {commonOne,selfDvd,dvdZero} from './euclid.mjs'
import {nonunit,nonzero,reverseNe} from './prime.mjs'
import {coprimeCount as H} from './count-graph.mjs'
import {countAt,withTotient,countsAgree,sameTotient} from './counting.mjs'

// Prefix counts can advance by zero or one. The interval theorem below
// bounds the change on any subinterval, including an empty one.
const [n,k,l,x,y,z,r,u,d,t]=vars('number length end value next previous size u divisor result')
export const totAt=(n,f)=>{
  const a=v('totient')
  return all(a,imp(T(n,a),f(a)))
}
export const atTot=(n,f,x,p,h='hyp')=>{
  const a=v('totient')
  return invoke([a],[T(n,a)],f(a),[x],[p],h)
}
export const setLength=(n,k,l,x,h,p='hyp')=>change(t=>H(n,t,x),k,l,h,p)
export const setCount=(n,k,x,y,h,p='hyp')=>change(t=>H(n,k,t),x,y,h,p)
export const setInput=(a,b,x,h,p='hyp')=>change(t=>T(t,x),a,b,h,p)
export const setTot=(n,x,y,h,p)=>setCount(n,n,x,y,h,p)
export const emptyCount=n=>use('coprime_count_start',n)
export const hit=(n,k,x,p,h)=>apply('coprime_count_hit',[n,k,x],[p,h])
export const miss=(n,k,x,p,h)=>apply('coprime_count_miss',[n,k,x],[p,h])
export const advance=(n,k,x,y,p,q)=>apply('coprime_count_at_succ',[n,k,x,y],[p,q])
export const ifHit=(n,k,x,y,h,p,q)=>mp(C(n,k),left(imp(neg(C(n,k)),eq(y,x)),advance(n,k,x,y,p,q)),h)
export const ifMiss=(n,k,x,y,h,p,q)=>mp(neg(C(n,k)),right(imp(C(n,k),eq(y,s(x))),advance(n,k,x,y,p,q)),h)
const range=(x,y,r)=>and(le(x,y),le(y,add(x,r)))
const atStart=countsAgree(n,k,x,y,'hyp',setLength(n,add(k,0),k,y,'ring'))
const initial=gen(y,intro(both(fromEq(x,y,atStart),fromEq(y,add(x,0),via(x,sym(atStart),'ring')))))
const end=add(k,r),next=setLength(n,add(k,s(r)),s(end),y,'ring')
const byOne=change(t=>range(x,t,s(r)),s(z),y,sym(ifHit(n,end,z,y,'hyp','hyp',next)),
  both(trans(x,z,s(z),'hyp',use('le_succ',z)),
    convert(s(z),add(x,s(r)),s(z),s(add(x,r)),succLe(z,add(x,r)))))
const stay=change(t=>range(x,t,s(r)),z,y,sym(ifMiss(n,end,z,y,'hyp','hyp',next)),
  both('hyp',trans(z,add(x,r),add(x,s(r)),'hyp',plus(x,x,r,s(r),refl(x),use('le_succ',r)))))
const ih=invoke([u],[H(n,end,u)],range(x,u,r),[z])
const step=gen(y,intro(countAt(n,end,z,unpack([le(x,z),le(z,add(x,r))],ih,
  cases(range(x,y,s(r)),C(n,end),byOne,stay)))))
lemma('coprime_count_interval',[n,k,x],[H(n,k,x)],every([r,y],imp(H(n,add(k,r),y),range(x,y,r))),
  induct(r,initial,step))
const interval=(n,k,x,r,y,h,p)=>invoke([d,u],[H(n,add(k,d),u)],range(x,u,d),[r,y],[p],
  apply('coprime_count_interval',[n,k,x],[h]))
lemma('coprime_count_mono',[n,k,l,x,y],[le(k,l),H(n,k,x),H(n,l,y)],le(x,y),
  gap(r,k,l,left(le(y,add(x,r)),interval(n,k,x,r,y,'hyp',setLength(n,l,add(k,r),y,sym())))))
export const countMono=(n,k,l,x,y,h,p,q)=>apply('coprime_count_mono',[n,k,l,x,y],[h,p,q])
const allCounted=interval(n,0,0,k,x,emptyCount(n),setLength(n,k,add(0,k),x,'ring'))
lemma('coprime_count_le',[n,k,x],[H(n,k,x)],le(x,k),
  convert(x,k,x,add(0,k),right(le(0,x),allCounted)))

// For n > 1 the first position misses and the second position hits.
// When n = 1 the first position already hits.
export const oneLeft=n=>reverse(C(1,n),imp('bot','bot'),use('nat_coprime_one_left_iff',n),intro('hyp'))
export const oneRight=n=>reverse(C(n,1),imp('bot','bot'),use('nat_coprime_one_right_iff',n),intro('hyp'))
export const atOne=(n,h)=>miss(n,0,0,emptyCount(n),intro(mp(eq(n,1),nonunit(n,h),
  commonOne(n,0,n,selfDvd(n),dvdZero(n)))))
export const atTwo=(n,h)=>hit(n,1,0,atOne(n,h),oneRight(n))
export const t0=emptyCount(0),t1=hit(1,0,0,emptyCount(1),oneLeft(0)),t2=atTwo(2,refl(2))
for(const [i,key,y,p] of [[0,'zero',0,t0],[1,'one',1,t1],[2,'two',1,t2]]){
  lemma('nat_totient_'+key,[x],[T(i,x)],eq(x,y),sameTotient(i,x,y,'hyp',p))
}
lemma('nat_totient_le',[n,x],[T(n,x)],le(x,n),apply('coprime_count_le',[n,n,x]))
const atEnd=interval(n,1,0,r,x,atOne(n),setLength(n,n,add(1,r),x,sym()))
const short=convert(s(x),n,s(x),s(add(0,r)),succLe(x,add(0,r),right(le(0,x),atEnd)),
  'ring',via(add(1,r),'ring','hyp'))
lemma('nat_totient_lt',[n],[lt(1,n)],totAt(n,x=>lt(x,n)),
  gen(x,intro(gap(r,1,n,short,weaken(1,n)))))
const unitCase=fromEq(1,x,sym(apply('nat_totient_one',[x],[setInput(n,1,x,'hyp')])))
const nonunitCase=have(lt(1,n),strict(1,n,'hyp',reverseNe(n,1)),countMono(n,2,n,1,x,'hyp',atTwo(n)))
lemma('totient_positive',[n,x],[lt(0,n),T(n,x)],lt(0,x),cases(lt(0,x),eq(n,1),unitCase,nonunitCase))
export const tPos=(n,x,h,p)=>apply('totient_positive',[n,x],[h,p])
export const tLe=(n,x,p)=>apply('nat_totient_le',[n,x],[p])
const zeroAt=totAt(n,x=>eq(x,0)),positiveAt=totAt(n,x=>lt(0,x))
const positive=withTotient(n,x,mp(eq(x,0),nonzero(x,tPos(n,x,pos(n))),atTot(n,t=>eq(t,0),x)))
lemma('nat_totient_eq_zero',[n],[],iff(zeroAt,eq(n,0)),both(intro(['dne',intro(positive)]),
  intro(gen(x,intro(apply('nat_totient_zero',[x],[setInput(n,0,x,'hyp')]))))))
lemma('nat_totient_pos',[n],[],iff(positiveAt,lt(0,n)),both(
  intro(withTotient(n,x,ltLe(0,x,n,atTot(n,t=>lt(0,t),x),tLe(n,x)))),
  intro(gen(x,intro(tPos(n,x))))))
