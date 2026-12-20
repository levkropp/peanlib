import {vars,v,s,eq,lt,le,neg,imp,impl,and,all,every,ex,gen,gens,intro,intros,mp,ap,both,left,
  right,unpack,obtain,obtainAll,witness,via,sym,lemma,apply,use,have,invoke,induct,absurd,
  cases} from './calculus.mjs'
import {refl,zero,prev,succLe,conflict,strict,ne,ltLe,change,unsucc} from './order.mjs'
import {entry} from './sequence.mjs'
import {appendCode} from './append.mjs'
import {select,choices} from './matrix.mjs'
import {readEntry,sameEntry} from './entry.mjs'
import {valid,readValid,readBack,tabulate,tabulated,realize} from './tabulate.mjs'

export function mapsInto(a,b,n,m){
  return valid((i,x)=>lt(x,m),a,b,n)
}
export function maps(a,b,n,m,i,x,p,q,r){
  return readValid((i,x)=>lt(x,m),a,b,n,i,x,p,q,r)
}
export function injective(a,b,n){
  const [i,j,x]=vars('i j value')
  return every([i,j,x],impl(lt(i,n),lt(j,n),entry(a,b,i,x),entry(a,b,j,x),eq(i,j)))
}
export function inj(a,b,n,k,l,y,p,q,r,u,d){
  const [i,j,x]=vars('i j value')
  return invoke([i,j,x],[lt(i,n),lt(j,n),entry(a,b,i,x),entry(a,b,j,x)],eq(i,j),
    [k,l,y],[p,q,r,u],d)
}
export function surjective(a,b,n,m){
  const [i,x]=vars('index value')
  return all(x,imp(lt(x,m),ex(i,and(lt(i,n),entry(a,b,i,x)))))
}
export function preimage(a,b,n,m,y,p,d){
  const [i,x]=vars('index value')
  return invoke([x],[lt(x,m)],ex(i,and(lt(i,n),entry(a,b,i,x))),[y],[p],d)
}
const [a,b,c,d,n,m,i,j,x,y,z,w,t,u,k]=vars('code stride newCode newStride length bound i j x pivot out w t u k')

// Replace the top value m by the value y of the removed last element.
// All other values are retained. No arithmetic subtraction is needed.
export function relocate(a,b,m,y){
  return (i,z)=>{
    const x=v('old')
    return ex(x,and(entry(a,b,i,x),select(x,m,y,x,z)))
  }
}
const moved=relocate(a,b,m,y)
tabulate('array_tabulate_relocation',[a,b,m,y],moved)
lemma('array_relocate',[a,b,m,y,n],[],realize(moved,n),
  tabulated('array_tabulate_relocation',[a,b,m,y],moved,n,gen(i,intro(
    obtain(x,entry(a,b,i,x),readEntry(a,b,i),obtain(z,select(x,m,y,x,z),
      use('matrix_selector_total',x,m,y,x),witness(z,witness(x,both('hyp','hyp')))))))))
// The relabeling is one-to-one away from the removed pivot. If y=m
// then every surviving entry was strictly below m already.
const hit=(x,z)=>mp(eq(x,m),left(choices(x,m,y,x,z)[1]))
const miss=(x,z)=>mp(neg(eq(x,m)),right(choices(x,m,y,x,z)[0]))
lemma('array_relocate_bound',[m,y,x,z],[le(y,m),le(x,m),neg(eq(x,y)),select(x,m,y,x,z)],lt(z,m),
  cases(lt(z,m),eq(x,m),
    change(v=>lt(v,m),y,z,sym(hit(x,z)),strict(y,m,'hyp',
      intro(mp(eq(x,y),'hyp',via(m,'hyp',sym()))))),
    change(v=>lt(v,m),x,z,sym(miss(x,z)),strict(x,m))))
lemma('array_relocate_cancel',[m,y,x,w,z],
  [neg(eq(x,y)),neg(eq(w,y)),select(x,m,y,x,z),select(w,m,y,w,z)],eq(x,w),
  cases(eq(x,w),eq(x,m),
    cases(eq(x,w),eq(w,m),via(m,'hyp',sym()),
      absurd(mp(eq(w,y),'hyp',via(z,sym(miss(w,z)),hit(x,z))))),
    cases(eq(x,w),eq(w,m),absurd(mp(eq(x,y),'hyp',via(z,sym(miss(x,z)),hit(w,z)))),
      via(z,sym(miss(x,z)),miss(w,z)))))
const widen=(i,n,h)=>ltLe(i,n,s(n),h,use('le_succ',n))
const old=(i,x)=>[entry(a,b,i,x),select(x,m,y,x,z)]
const unpackMove=(i,x,f)=>obtain(x,and(...old(i,x)),readValid(moved,c,d,n,i,z),
  unpack(old(i,x),'hyp',f))
const away=(i,x)=>intro(mp(eq(i,n),ne(i,n),
  inj(a,b,s(n),i,n,y,widen(i,n),refl(s(n)),
    change(t=>entry(a,b,i,t),x,y,'hyp','hyp'))))
const bounded=gens([i,z],intros(2,unpackMove(i,x,apply('array_relocate_bound',[m,y,x,z],[
  unsucc(y,m,maps(a,b,s(n),s(m),n,y,refl(s(n)))),
  unsucc(x,m,maps(a,b,s(n),s(m),i,x,widen(i,n))),away(i,x)]))))
const different=gens([i,j,z],intros(4,unpackMove(i,x,unpackMove(j,w,
  inj(a,b,s(n),i,j,w,widen(i,n),widen(j,n),change(t=>entry(a,b,i,t),x,w,
    apply('array_relocate_cancel',[m,y,x,w,z],[away(i,x),away(j,w)]),'hyp'))))))
const inputs=(a,b,n,m)=>[mapsInto(a,b,n,m),injective(a,b,n)]
lemma('finite_restrict',[a,b,c,d,n,m,y],[...inputs(a,b,s(n),s(m)),entry(a,b,n,y),valid(moved,c,d,n)],
  and(...inputs(c,d,n,m)),both(bounded,different))

// General pigeonhole theorem with no assumptions about either size.
const assertion=(n,a,b,m)=>impl(...inputs(a,b,n,m),le(n,m))
const size=m=>{
  const [n,a,b]=vars('length code stride')
  return every([n,a,b],assertion(n,a,b,m))
}
const zeroCase=(m,more)=>gens([n,a,b],intros(2,cases(le(n,m),eq(n,0),
  change(t=>le(t,m),0,n,sym(),zero(m)),more)))
const impossible=obtain(x,entry(a,b,0,x),readEntry(a,b,0),absurd(conflict(x,0,
  maps(a,b,n,0,0,x,strict(0,n,zero(n),intro(mp(eq(n,0),'hyp',sym())))),zero(x))))
const down=unpack(inputs(c,d,n,m),apply('finite_restrict',[a,b,c,d,n,m,y]),
  succLe(n,m,invoke([k,t,u],inputs(t,u,k,m),le(k,m),[n,c,d])))
lemma('finite_restrict_step',[m,n,a,b],[size(m),...inputs(a,b,s(n),s(m))],le(s(n),s(m)),
  obtain(y,entry(a,b,n,y),readEntry(a,b,n),
    obtainAll([c,d],valid(moved,c,d,n),use('array_relocate',a,b,m,y,n),down)))
const successor=obtain(k,eq(n,s(k)),prev(n),
  change(t=>le(t,s(m)),s(k),n,sym(),apply('finite_restrict_step',[m,k,a,b],['hyp',
    change(t=>mapsInto(a,b,t,s(m)),n,s(k),'hyp','hyp'),change(t=>injective(a,b,t),n,s(k),'hyp','hyp')])))
lemma('finite_injection_size',[],[],all(m,size(m)),induct(m,zeroCase(0,impossible),zeroCase(s(m),successor)))
// Appending a missing value to an injection gives a larger injection.
// This also covers n=0 without requiring an inhabitant of the domain.
export function missing(a,b,n,y){
  const i=v('i')
  return neg(ex(i,and(lt(i,n),entry(a,b,i,y))))
}
const newOrOld=(i,G,h,l)=>cases(G,eq(i,n),h,have(lt(i,n),strict(i,n,unsucc(i,n)),l))
const latest=(i,x)=>sameEntry(c,d,n,x,y,change(t=>entry(c,d,t,x),i,n,'hyp','hyp'))
const fallback=(i,x)=>readBack(a,b,c,d,n,i,x)
const extraBound=gens([i,x],intros(2,newOrOld(i,lt(x,m),
  change(t=>lt(t,m),y,x,sym(latest(i,x)),'hyp'),maps(a,b,n,m,i,x,'hyp',fallback(i,x)))))
const absent=(i,j,x)=>absurd(mp(ex(t,and(lt(t,n),entry(a,b,t,y))),'hyp',
  witness(j,both('hyp',change(t=>entry(a,b,j,t),x,y,latest(i,x),fallback(j,x))))))
const extraInj=gens([i,j,x],intros(4,newOrOld(i,eq(i,j),
  newOrOld(j,eq(i,j),via(n,'hyp',sym()),absent(i,j,x)),
  newOrOld(j,eq(i,j),absent(j,i,x),inj(a,b,n,i,j,x,'hyp','hyp',fallback(i,x),fallback(j,x))))))
const sized=(m,n,a,b,p,q)=>ap(use('finite_injection_size',m,n,a,b),[mapsInto(a,b,n,m),p],[injective(a,b,n),q])
lemma('finite_missing',[a,b,n,m,y],[...inputs(a,b,n,m),lt(y,m),missing(a,b,n,y)],lt(n,m),
  appendCode(a,b,n,y,c,d,sized(m,s(n),c,d,extraBound,extraInj)))
lemma('finite_injective_surjective',[a,b,n],inputs(a,b,n,n),surjective(a,b,n,n),
  gen(y,intro(['dne',intro(conflict(n,n,apply('finite_missing',[a,b,n,n,y]),refl(n)))])))

// A permutation preserving an initial block cannot enter that block
// from outside. The weaker hypothesis of injectivity suffices.
const bothWays=(i,x,m)=>and(imp(lt(i,m),lt(x,m)),imp(lt(x,m),lt(i,m)))
export function preservesBlock(a,b,n,m){
  const [i,x]=vars('i value')
  return every([i,x],impl(lt(i,n),entry(a,b,i,x),bothWays(i,x,m)))
}
const injPrefix=gens([i,j,x],intros(4,inj(a,b,n,i,j,x,ltLe(i,m,n),ltLe(j,m,n))))
const onto=apply('finite_injective_surjective',[a,b,m],['hyp',injPrefix])
const hitParts=[lt(j,m),entry(a,b,j,x)]
const reverse=intro(obtain(j,and(...hitParts),preimage(a,b,m,m,x),
  unpack(hitParts,'hyp',change(t=>lt(t,m),j,i,inj(a,b,n,j,i,x,ltLe(j,m,n)),'hyp'))))
lemma('finite_block',[a,b,n,m],[le(m,n),injective(a,b,n),mapsInto(a,b,m,m)],preservesBlock(a,b,n,m),
  have(surjective(a,b,m,m),onto,gens([i,x],intros(2,both(intro(maps(a,b,m,m,i,x)),reverse)))))
