import {vars,v,s,eq,lt,le,neg,imp,impl,and,conj,every,exists,ex,gen,gens,intro,intros,mp,pack,
  both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,
  invoke,absurd,cases} from './calculus.mjs'
import {succLe,change} from './order.mjs'
import {entry} from './sequence.mjs'
import {prefix} from './append.mjs'
import {readEntry,sameEntry} from './entry.mjs'
import {valid,readValid,tabulate,tabulated} from './tabulate.mjs'
import {mapsInto,maps,injective,inj} from './finite.mjs'
import {skip,widenSlot,narrowSlot} from './minor.mjs'

// A permutation of n is a bounded injection. Surjectivity of every such
// table was established independently by finite_injective_surjective.
export const permParts=(a,b,n)=>[mapsInto(a,b,n,n),injective(a,b,n)]
export const permutation=(a,b,n)=>and(...permParts(a,b,n))
export function links(a,b,c,d,n,t,r){
  const [i,x,u,z]=vars('index image position value')
  return every([i,x,u,z],impl(lt(i,n),entry(c,d,i,x),skip(t,i,u),entry(a,b,u,z),skip(r,x,z)))
}
export const deleted=(a,b,c,d,n,t,r)=>and(entry(a,b,t,r),links(a,b,c,d,n,t,r))
export function linked(a,b,c,d,n,t,r,I,X,U,Z,p,q,w,h,D){
  const [i,x,u,z]=vars('index image position value')
  return invoke([i,x,u,z],[lt(i,n),entry(c,d,i,x),skip(t,i,u),entry(a,b,u,z)],skip(r,x,z),
    [I,X,U,Z],[p,q,w,h],D)
}
const [a,b,c,d,n,t,r,i,j,x,y,u,w,z,v0,l,k]=vars('code stride minor minorStride size column row i j x y u w z v l k')
const args=[a,b,c,d,n,t,r],bounds=[le(t,n),le(r,n)]
const link=(i,x,u,z,p,q,h,e)=>linked(...args,i,x,u,z,p,q,h,e)
const up=(i,u)=>widenSlot(t,i,u,n)
const down=(i,u)=>narrowSlot(t,i,u,n)
const lift=(i,u,f)=>obtain(u,skip(t,i,u),use('minor_index_total',t,i),f)
const lower=(u,i,f)=>obtain(i,skip(t,i,u),apply('minor_index_inverse',[t,u]),have(lt(i,n),down(i,u),f))
const source=(u,z,f)=>obtain(z,entry(a,b,u,z),readEntry(a,b,u),f)
const small=(i,x,f)=>obtain(x,entry(c,d,i,x),readEntry(c,d,i),f)

// Deleting a pivot preserves boundedness. Equal images in the minor
// give equal images in the original and hence equal source indices.
const deleteBound=gens([i,x],intros(2,lift(i,u,source(u,z,
  narrowSlot(r,x,z,n,'hyp',link(i,x,u,z),maps(a,b,s(n),s(n),u,z,up(i,u)))))))
const sameOld=apply('minor_index_unique',[r,x,z,w],[link(i,x,u,z),link(j,x,v0,w)])
const agree=inj(a,b,s(n),u,v0,z,up(i,u),up(j,v0),'hyp',
  change(h=>entry(a,b,v0,h),w,z,sym(sameOld),'hyp'))
const equalIndices=apply('minor_index_injective',[t,i,j,u],['hyp',
  change(h=>skip(t,j,h),v0,u,sym(agree),'hyp')])
const deleteInj=gens([i,j,x],intros(4,lift(i,u,lift(j,v0,source(u,z,source(v0,w,equalIndices))))))
lemma('perm_contract',args,[...bounds,links(...args),permutation(a,b,s(n))],permutation(c,d,n),
  unpack(permParts(a,b,s(n)),'hyp',both(deleteBound,deleteInj)))

// For the converse handle the pivot separately, then use the inverse
// index lemma to reduce every non-pivot position to one of the minor.
const atPivot=(u,z)=>sameEntry(a,b,t,z,r,change(h=>entry(a,b,h,z),u,t,'hyp','hyp'))
const apart=(u,v,z)=>lower(v,j,small(j,y,absurd(mp(eq(z,r),
  apply('minor_index_avoid',[r,y,z],[link(j,y,v,z)]),atPivot(u,z)))))
const insertBound=gens([u,z],intros(2,cases(lt(z,s(n)),eq(u,t),
  change(h=>lt(h,s(n)),r,z,sym(atPivot(u,z)),succLe(r,n)),
  lower(u,i,small(i,x,widenSlot(r,x,z,n,'hyp',link(i,x,u,z),maps(c,d,n,n,i,x)))))))
const sameSmall=apply('minor_index_injective',[r,x,y,z],[link(i,x,u,z),link(j,y,v0,z)])
const close=inj(c,d,n,i,j,x,'hyp','hyp','hyp',
  change(h=>entry(c,d,j,h),y,x,sym(sameSmall),'hyp'))
const original=apply('minor_index_unique',[t,i,u,v0],['hyp',
  change(h=>skip(t,h,v0),j,i,sym(close),'hyp')])
const distinct=lower(u,i,lower(v0,j,small(i,x,small(j,y,original))))
const insertInj=gens([u,v0,z],intros(4,cases(eq(u,v0),eq(u,t),
  cases(eq(u,v0),eq(v0,t),via(t,'hyp',sym()),apart(u,v0,z)),
  cases(eq(u,v0),eq(v0,t),apart(v0,u,z),distinct))))
lemma('perm_extend',args,[...bounds,deleted(...args),permutation(c,d,n)],permutation(a,b,s(n)),
  unpack([entry(a,b,t,r),links(...args)],'hyp',
    unpack(permParts(c,d,n),'hyp',both(insertBound,insertInj))))
lemma('perm_minor_iff',args,[...bounds,deleted(...args)],
  and(imp(permutation(a,b,s(n)),permutation(c,d,n)),imp(permutation(c,d,n),permutation(a,b,s(n)))),
  both(intro(apply('perm_contract',args,['hyp','hyp',right(entry(a,b,t,r))])),
    intro(apply('perm_extend',args))))
// A minor actually exists. Tabulate, at each new position, the
// preimage under the row omission of the original entry.
export const reduced=(a,b,t,r)=>(i,x)=>{
  const [u,z]=vars('position value')
  return exists([u,z],conj(skip(t,i,u),entry(a,b,u,z),skip(r,x,z)))
}
const red=reduced(a,b,t,r)
tabulate('perm_tabulate_minor',[a,b,t,r],red)
const nz=apply('minor_index_avoid',[t,i,u])
const safe=intro(mp(eq(u,t),nz,inj(a,b,s(n),u,t,r,up(i,u),succLe(t,n),
  change(h=>entry(a,b,u,h),z,r,'hyp','hyp'))))
const smaller=gen(i,intro(lift(i,u,source(u,z,obtain(x,skip(r,x,z),
  apply('minor_index_inverse',[r,z],[safe]),witnesses([x,u,z],pack('hyp','hyp','hyp')))))))
const redInputs=[skip(t,i,v0),entry(a,b,v0,w),skip(r,x,w)]
const readSmall=apply('minor_index_unique',[t,i,u,v0])
const sameValue=sameEntry(a,b,u,w,z,change(h=>entry(a,b,h,w),v0,u,sym(readSmall),'hyp'))
const validSmall=gens([i,x,u,z],intros(4,obtainAll([v0,w],conj(...redInputs),
  readValid(red,c,d,n,i,x),unpack(redInputs,'hyp',change(h=>skip(r,x,h),w,z,sameValue,'hyp')))))
const deleteParts=[permutation(c,d,n),deleted(...args)]
const minorWitness=have(links(...args),validSmall,
  witnesses([c,d],pack(apply('perm_contract',args),'hyp','hyp')))
lemma('perm_delete',[a,b,n,t,r],[...bounds,entry(a,b,t,r),permutation(a,b,s(n))],
  exists([c,d],and(...deleteParts)),
  unpack(permParts(a,b,s(n)),'hyp',obtainAll([c,d],valid(red,c,d,n),
    tabulated('perm_tabulate_minor',[a,b,t,r],red,n,smaller),minorWitness)))

// Insertion constructs the larger table for every pivot, including
// insertion in the empty permutation. No decoding oracle is involved.
const rowParts=(c,d,t,r,u,z,i,x)=>[skip(t,i,u),entry(c,d,i,x),skip(r,x,z)]
const rowWitness=(c,d,t,r,u,z)=>{
  const [i,x]=vars('i x')
  return exists([i,x],conj(...rowParts(c,d,t,r,u,z,i,x)))
}
export const expanded=(c,d,t,r)=>(u,z)=>and(imp(eq(u,t),eq(z,r)),
  imp(neg(eq(u,t)),rowWitness(c,d,t,r,u,z)))
const ext=expanded(c,d,t,r)
tabulate('perm_tabulate_larger',[c,d,t,r],ext)
const fillRow=lower(u,i,small(i,x,obtain(z,skip(r,x,z),use('minor_index_total',r,x),
  witness(z,both(intro(absurd(mp(eq(u,t),'hyp'))),
    intro(witnesses([i,x],pack('hyp','hyp','hyp'))))))))
const bigger=gen(u,intro(cases(ex(z,ext(u,z)),eq(u,t),
  witness(r,both(intro('rfl'),intro(absurd(mp(eq(u,t),'hyp'))))),fillRow)))
const newPivot=source(t,z,change(h=>entry(a,b,t,h),z,r,
  mp(eq(t,t),left(imp(neg(eq(t,t)),rowWitness(c,d,t,r,t,z)),
    readValid(ext,a,b,s(n),t,z,succLe(t,n))),'rfl'),'hyp'))
const largerInputs=rowParts(c,d,t,r,u,z,j,y)
const loc=apply('minor_index_injective',[t,i,j,u])
const sameInner=sameEntry(c,d,i,y,x,change(h=>entry(c,d,h,y),j,i,sym(loc),'hyp'))
const newLink=gens([i,x,u,z],intros(4,obtainAll([j,y],conj(...largerInputs),
  mp(neg(eq(u,t)),right(imp(eq(u,t),eq(z,r)),readValid(ext,a,b,s(n),u,z,up(i,u))),nz),
  unpack(largerInputs,'hyp',change(h=>skip(r,h,z),y,x,sameInner,'hyp')))))
const insertParts=[permutation(a,b,s(n)),deleted(...args)]
const insertWitness=have(deleted(...args),both(newPivot,newLink),
  witnesses([a,b],both(apply('perm_extend',args),'hyp')))
lemma('perm_insert',[c,d,n,t,r],[...bounds,permutation(c,d,n)],exists([a,b],and(...insertParts)),
  obtainAll([a,b],valid(ext,a,b,s(n)),tabulated('perm_tabulate_larger',[c,d,t,r],ext,s(n),bigger),
    insertWitness))
// Codes need not be unique. Both constructions are unique at every
// live position, which is the equality relevant to subsequent proofs.
const columns=[a,b,l,k,n,t,r],rows=[l,k,c,d,n,t,r]
const sameMinor=apply('minor_index_injective',[r,x,y,z],
  [link(i,x,u,z),linked(...columns,i,y,u,z)])
const contracts=gens([i,x],intros(2,obtain(y,entry(l,k,i,y),readEntry(l,k,i),
  lift(i,u,source(u,z,change(h=>entry(l,k,i,h),y,x,sym(sameMinor),'hyp'))))))
lemma('perm_delete_unique',[...args,l,k],[links(...args),links(...columns)],prefix(c,d,l,k,n),contracts)
const sameEnlargement=apply('minor_index_unique',[r,x,w,z],
  [linked(...rows,i,x,u,w),link(i,x,u,z)])
const extOld=lower(u,i,small(i,x,obtain(w,entry(l,k,u,w),readEntry(l,k,u),
  change(h=>entry(l,k,u,h),w,z,sameEnlargement,'hyp'))))
const extPivot=change(h=>entry(l,k,h,z),t,u,sym(),
  change(h=>entry(l,k,t,h),r,z,sym(atPivot(u,z)),'hyp'))
const extendsBoth=gens([u,z],intros(2,cases(entry(l,k,u,z),eq(u,t),extPivot,extOld)))
lemma('perm_insert_unique',[...args,l,k],[le(t,n),deleted(...args),deleted(...rows)],prefix(a,b,l,k,s(n)),
  unpack([entry(a,b,t,r),links(...args)],'hyp',
    unpack([entry(l,k,t,r),links(...rows)],'hyp',extendsBoth)))
