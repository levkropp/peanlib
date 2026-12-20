import {vars,add,eq,lt,le,neg,imp,impl,and,conj,every,exists,ex,gen,gens,intro,intros,mp,pack,
  both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,lemma,apply,use,have,
  invoke,absurd,cases,congr} from './calculus.mjs'
import {opposite,strict,ne,ltLe,weaken,eqLE,change,notLe} from './order.mjs'
import {entry} from './sequence.mjs'
import {sameEntry,readEntry} from './entry.mjs'
import {injective,inj} from './finite.mjs'
import {product,multiply,uniqueProduct,nz,nonzeroAt,factorsNZ,resultNZ,productSupport} from './product.mjs'

// |x-y| = z on natural numbers. The two possible orientations are
// represented by the usual first-order disjunction, ¬P → Q.
import {distance} from './graphs.mjs'
export {distance}
const [x,y,z,w,t,u,r,a,b,i,j,n,p,q,k,l]=vars('left right gap other t u r code stride i j length result inner k l')
lemma('distance_total',[x,y],[],ex(z,distance(x,y,z)),
  cases(ex(z,distance(x,y,z)),le(x,y),
    gap(z,x,y,witness(z,intro(absurd(mp(eq(add(x,z),y),'hyp'))))),
    gap(z,y,x,witness(z,intro('hyp')),opposite(x,y))))
const back=(x,y,z)=>mp(neg(eq(add(x,z),y)),'hyp')
const equal=(x,y,z,w)=>mp(eq(add(x,z),add(x,w)),use('add_left_cancel',z,w,x),via(y,'hyp',sym()))
const coincide=(x,y,z,w)=>have(eq(x,y),eqLE(x,y,witness(z,'hyp'),witness(w,'hyp')),
  have(eq(add(x,w),y),via(add(y,w),congr(t,add(t,w),x,y),x,'hyp','hyp'),equal(x,y,z,w)))
lemma('distance_unique',[x,y,z,w],[distance(x,y,z),distance(x,y,w)],eq(z,w),
  cases(eq(z,w),eq(add(x,z),y),
    cases(eq(z,w),eq(add(x,w),y),equal(x,y,z,w),
      have(eq(add(y,w),x),back(x,y,w),coincide(x,y,z,w))),
    have(eq(add(y,z),x),back(x,y,z),
      cases(eq(z,w),eq(add(x,w),y),coincide(y,x,z,w),
        have(eq(add(y,w),x),back(x,y,w),equal(y,x,z,w))))))
lemma('distance_zero',[x,y],[],and(imp(distance(x,y,0),eq(x,y)),imp(eq(x,y),distance(x,y,0))),
  both(intro(cases(eq(x,y),eq(add(x,0),y),via(add(x,0),sym(['add0',x]),'hyp'),
    via(add(y,0),sym(back(x,y,0)),['add0',y]))),intros(2,via(y,['add0',y],sym()))))

const pieces=(a,b,j,i,z,x,y)=>[entry(a,b,i,x),entry(a,b,j,y),distance(x,y,z)]
export const difference=(a,b,j)=>(i,z)=>{
  const [x,y]=vars('xi xj')
  return exists([x,y],conj(...pieces(a,b,j,i,z,x,y)))
}
const diff=(j,i,z)=>difference(a,b,j)(i,z)
const get=(j,i,z,x,y,body,d='hyp')=>{
  const fs=pieces(a,b,j,i,z,x,y)
  return obtainAll([x,y],conj(...fs),d,unpack(fs,'hyp',body))
}
lemma('difference_total',[a,b,j,i],[],ex(z,diff(j,i,z)),
  obtain(x,entry(a,b,i,x),readEntry(a,b,i),
    obtain(y,entry(a,b,j,y),readEntry(a,b,j),
      obtain(z,distance(x,y,z),use('distance_total',x,y),witnesses([z,x,y],pack('hyp','hyp','hyp'))))))
lemma('difference_unique',[a,b,j,i,z,w],[diff(j,i,z),diff(j,i,w)],eq(z,w),
  get(j,i,z,x,y,get(j,i,w,t,u,apply('distance_unique',[x,y,z,w],['hyp',
    change(h=>distance(x,h,w),u,y,sameEntry(a,b,j,u,y),
      change(h=>distance(h,u,w),t,x,sameEntry(a,b,i,t,x),'hyp'))]))))
lemma('difference_equal',[a,b,j,i,x],[entry(a,b,i,x),entry(a,b,j,x)],diff(j,i,0),
  witnesses([x,x],pack('hyp','hyp',intro(['add0',x]))))

// The inner product uses exactly the indices i<j. Its length is the
// current outer index, including the empty product at j=0.
const D=difference(a,b,j)
const du=(i,x,y)=>apply('difference_unique',[a,b,j,i,x,y])
multiply('vd_row',[a,b,j],D,i=>use('difference_total',a,b,j,i),du)
productSupport('vd_row',[a,b,j],D,du)
export const rowProduct=(a,b)=>(j,q)=>product(difference(a,b,j),j,q)
export const absoluteVandermonde=(a,b,n,p)=>product(rowProduct(a,b),n,p)
const rows=rowProduct(a,b)
const ru=(j,x,y)=>uniqueProduct('vd_row',[a,b,j],difference(a,b,j),j,x,y)
multiply('vandermonde',[a,b],rows,j=>use('vd_row_total',a,b,j,j),ru)
productSupport('vandermonde',[a,b],rows,ru)
const VD=(n,p)=>absoluteVandermonde(a,b,n,p)
const separated=(n)=>{
  const [i,j]=vars('i j')
  return every([i,j],impl(lt(i,j),lt(j,n),neg(diff(j,i,0))))
}
const distinct=(i,j,d)=>{
  const [l,k]=vars('l k')
  return invoke([l,k],[lt(l,k),lt(k,n)],neg(diff(k,l,0)),[i,j],[d])
}
const outer=factorsNZ('vandermonde',[a,b],rows,n,p)
const rowNZ=intro(mp(rows(j,0),nonzeroAt(rows,n,j,'hyp',outer),
  change(h=>rows(j,h),q,0,'hyp','hyp')))
const inner=factorsNZ('vd_row',[a,b,j],D,j,q,'hyp',rowNZ)
lemma('vd_separate',[a,b,n,p],[VD(n,p),nz(p)],separated(n),
  gens([i,j],intros(2,obtain(q,rows(j,q),use('vd_row_total',a,b,j,j),nonzeroAt(D,j,i,'hyp',inner)))))
const repeat=(i,j,d)=>absurd(mp(diff(j,i,0),distinct(i,j,d),
  apply('difference_equal',[a,b,j,i,x])))
lemma('vd_distinct',[a,b,n],[separated(n)],injective(a,b,n),
  gens([i,j,x],intros(4,cases(eq(i,j),eq(i,j),'hyp',
    cases(eq(i,j),le(i,j),repeat(i,j,strict(i,j)),repeat(j,i,notLe(i,j)))))))
const same=mp(distance(x,y,0),left(imp(eq(x,y),distance(x,y,0)),use('distance_zero',x,y)))
const collision=inj(a,b,n,i,j,x,ltLe(i,j,n,'hyp',weaken(j,n)),'hyp','hyp',
  change(h=>entry(a,b,j,h),y,x,sym(same),'hyp'))
lemma('vd_distances',[a,b,n],[injective(a,b,n)],separated(n),
  gens([i,j],intros(3,get(j,i,0,x,y,mp(eq(i,j),ne(i,j),collision)))))
const nonzero=gen(j,intro(intro(mp(eq(0,0),resultNZ('vd_row',[a,b,j],D,j,0,'hyp',
  gen(i,intro(distinct(i,j)))),'rfl'))))
lemma('vd_positive',[a,b,n,p],[VD(n,p),separated(n)],nz(p),resultNZ('vandermonde',[a,b],rows,n,p,'hyp',nonzero))
lemma('vandermonde_injective',[a,b,n,p],[VD(n,p)],
  and(imp(nz(p),injective(a,b,n)),imp(injective(a,b,n),nz(p))),
  both(intro(apply('vd_distinct',[a,b,n],[apply('vd_separate',[a,b,n,p])])),
    intro(apply('vd_positive',[a,b,n,p],['hyp',apply('vd_distances',[a,b,n])]))))
