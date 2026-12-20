import {vars,v,s,eq,lt,imp,impl,all,every,exists,ex,gen,gens,intro,intros,mp,both,obtain,
  obtainAll,witnesses,sym,lemma,apply,use,have,invoke,induct,absurd,cases} from './calculus.mjs'
import {refl,zero,conflict,strict,ltLe,change,unsucc} from './order.mjs'
import {entry} from './sequence.mjs'
import {appendCode,prefix,copyEntry} from './append.mjs'
import {readEntry,sameEntry} from './entry.mjs'

// Reading a preserved prefix works in both directions, by uniqueness.
const [a,b,c,d,n,i,x,y]=vars('code stride newCode newStride length index value original')
lemma('array_entry_unique',[a,b,i,x,y],[entry(a,b,i,x),entry(a,b,i,y)],eq(x,y),sameEntry(a,b,i,x,y))
lemma('array_entry_back',[a,b,c,d,n,i,x],[prefix(a,b,c,d,n),lt(i,n),entry(c,d,i,x)],entry(a,b,i,x),
  obtain(y,entry(a,b,i,y),readEntry(a,b,i),
    change(t=>entry(a,b,i,t),y,x,sameEntry(c,d,i,y,x,copyEntry(a,b,c,d,n,i,y)),'hyp')))
export const readBack=(a,b,c,d,n,i,x,p,q,r)=>apply('array_entry_back',[a,b,c,d,n,i,x],[p,q,r])

export function valid(P,a,b,n){
  const [i,x]=vars('index value')
  return every([i,x],impl(lt(i,n),entry(a,b,i,x),P(i,x)))
}
export function readValid(P,a,b,n,j,z,p,q,r){
  const [i,x]=vars('index value')
  return invoke([i,x],[lt(i,n),entry(a,b,i,x)],P(i,x),[j,z],[p,q],r)
}
export function totalOn(P,n){
  const [i,x]=vars('index value')
  return all(i,imp(lt(i,n),ex(x,P(i,x))))
}
export function realize(P,n){
  const [a,b]=vars('code stride')
  return exists([a,b],valid(P,a,b,n))
}

// A schema implemented by generating ordinary induction proofs. P is
// expanded before the task is pinned. It need not be single valued.
export function tabulate(key,params,P){
  const [a,b,c,d,n,i,j,x,y,t,z]=vars('code stride next step length i j x y t z')
  const bound=(i,n)=>ltLe(i,n,s(n),'hyp',use('le_succ',n))
  const value=(i,n,h)=>invoke([t],[lt(t,n)],ex(z,P(t,z)),[i],[h])
  const prior=gen(i,intro(value(i,s(n),bound(i,n))))
  const same=change(t=>P(n,t),y,x,sameEntry(c,d,n,y,x,'hyp',
    change(t=>entry(c,d,t,x),j,n,'hyp','hyp')),'hyp')
  const last=change(t=>P(t,x),n,j,sym(),same)
  const earlier=have(lt(j,n),strict(j,n,unsucc(j,n)),readValid(P,a,b,n,j,x,'hyp',
    readBack(a,b,c,d,n,j,x)))
  const next=witnesses([c,d],gens([j,x],intros(2,cases(P(j,x),eq(j,n),last,earlier))))
  const base=intro(witnesses([0,0],gens([j,x],intros(2,absurd(conflict(j,0,'hyp',zero(j)))))))
  const step=intro(obtainAll([a,b],valid(P,a,b,n),mp(totalOn(P,n),'hyp',prior),
    obtain(y,P(n,y),value(n,s(n),refl(s(n))),appendCode(a,b,n,y,c,d,next))))
  return lemma(key,params,[],all(n,imp(totalOn(P,n),realize(P,n))),induct(n,base,step))
}
export function tabulated(key,params,P,n,proof){
  const t=v('length')
  return invoke([t],[totalOn(P,t)],realize(P,t),[n],[proof],use(key,...params))
}
