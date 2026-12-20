import {vars,v,s,mul,eq,lt,neg,imp,and,all,every,gen,intro,mp,both,left,right,witness,sym,rw,
  lemma,apply,use,have,invoke,induct,absurd,cases} from './calculus.mjs'
import {refl,zero,fromEq,conflict,strict,ne,ltLe,change,unsucc,posMul} from './order.mjs'
import {entry,cells} from './sequence.mjs'
import {sameEntry,readEntry} from './entry.mjs'
import {foldScheme} from './fold.mjs'

export const {fold:product,declare:multiply,peel:peelProduct,uniqueValue:uniqueProduct} =
  foldScheme(mul,1,1,1,both(fromEq(s(1),s(mul(1,1))),witness(0,'ring')))

export const nz=x=>neg(eq(x,0))
export function noZero(P,n){
  const i=v('index')
  return all(i,imp(lt(i,n),neg(P(i,0))))
}
export function nonzeroAt(P,n,k,p,d){
  const i=v('index')
  return invoke([i],[lt(i,n)],neg(P(i,0)),[k],[p],d)
}
const [a,b]=vars('left right')
const positive=x=>strict(0,x,zero(x),intro(mp(eq(x,0),'hyp',sym())))
lemma('product_nonzero',[a,b],[nz(a),nz(b)],nz(mul(a,b)),
  intro(mp(eq(0,mul(a,b)),ne(0,mul(a,b),posMul(a,b,positive(a),positive(b))),sym())))
lemma('product_no_zero_left',[a,b],[nz(mul(a,b))],nz(a),
  intro(mp(eq(mul(a,b),0),'hyp',rw(a,0,'hyp'))))
lemma('product_no_zero_right',[a,b],[nz(mul(a,b))],nz(b),
  intro(mp(eq(mul(a,b),0),'hyp',rw(b,0,'hyp'))))

// If P has at most one value per position, every trace is nonzero
// exactly when zero is absent from each of its factors.
export const prodIff=(P,n,z)=>and(imp(nz(z),noZero(P,n)),imp(noZero(P,n),nz(z)))
export const prodProof=(key,params,P,n,z,d)=>mp(product(P,n,z),use(key+'_nonzero',...params,n,z),d)
export const factorsNZ=(key,params,P,n,z,d,h)=>mp(nz(z),left(imp(noZero(P,n),nz(z)),
  prodProof(key,params,P,n,z,d)),h)
export const resultNZ=(key,params,P,n,z,d,h)=>mp(noZero(P,n),right(imp(nz(z),noZero(P,n)),
  prodProof(key,params,P,n,z,d)),h)
export function productSupport(key,params,P,unique){
  const [n,x,y,z,i,t]=vars('length partial value result index t')
  const F=(n,z)=>product(P,n,z)
  const base=gen(z,intro(both(intro(gen(i,intro(absurd(conflict(i,0,'hyp',zero(i)))))),
    intro(change(t=>nz(t),1,z,sym(apply(key+'_zero',[...params,z])),['nz',0])))))
  const pair=invoke([t],[F(n,t)],prodIff(P,n,t),[x])
  const pos=change(t=>nz(t),z,mul(x,y),'hyp','hyp')
  const before=mp(nz(x),left(imp(noZero(P,n),nz(x)),pair),
    apply('product_no_zero_left',[x,y],[pos]))
  const current=intro(mp(eq(y,0),apply('product_no_zero_right',[x,y],[pos]),
    have(P(n,0),change(t=>P(t,0),i,n,'hyp','hyp'),unique(n,y,0))))
  const get=gen(i,intro(cases(neg(P(i,0)),eq(i,n),current,
    nonzeroAt(P,n,i,strict(i,n,unsucc(i,n)),before))))
  const earlier=gen(i,intro(nonzeroAt(P,s(n),i,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
  const initial=mp(noZero(P,n),right(imp(nz(x),noZero(P,n)),pair),earlier)
  const end=intro(mp(P(n,0),nonzeroAt(P,s(n),n,refl(s(n))),change(t=>P(n,t),y,0,'hyp','hyp')))
  const put=change(t=>nz(t),mul(x,y),z,sym(),apply('product_nonzero',[x,y],[initial,end]))
  const step=gen(z,intro(peelProduct(key,params,P,n,z,x,y,both(intro(get),intro(put)))))
  lemma(key+'_nonzero',params,[],all(n,all(z,imp(F(n,z),prodIff(P,n,z)))),induct(n,base,step))
}

const [code,stride]=vars('code stride')
const P=cells(code,stride),unique=(i,x,y)=>sameEntry(code,stride,i,x,y)
multiply('array_product',[code,stride],P,i=>readEntry(code,stride,i),unique)
productSupport('array_product',[code,stride],P,unique)
