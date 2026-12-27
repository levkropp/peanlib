import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,ltLe,change} from '../tools/order.mjs'
import {sum,peel,uniqueSum} from '../tools/sums.mjs'
// Each graph is an actual expanded first-order Nat relation, not a second-order variable.
// A universal bounded pointwise homogeneous linear relation survives its certified sum fold.
export function linearSumLaw(key,params,gs,lhs,rhs){
 const n=v('length'),i=v('index'), N=gs.length
 const vec=tag=>Array.from({length:N},(_,j)=>v(tag+j))
 const xs=vec('sum'),ps=vec('prefix'),ts=vec('term')
 const S=(n,z)=>gs.map((g,j)=>sum(g.term,n,z[j]))
 const T=(i,z)=>gs.map((g,j)=>g.term(i,z[j]))
 const R=z=>eq(lhs(z),rhs(z))
 const pt=n=>{const i=v('point'),z=vec('pointVal');return every([i,...z],impl(lt(i,n),...T(i,z),R(z)))}
 const prop=n=>{const z=vec('totalVal');return imp(pt(n),every(z,impl(...S(n,z),R(z))))}
 const point=(n,i,z,p)=>{const j=v('point'),u=vec('pointVal');return invoke([j,...u],[lt(j,n),...T(j,u)],R(u),[i,...z],[p,...z.map(()=> 'hyp')])}
 const baseEq=(()=>{let d='ring';for(let j=N-1;j>=0;j--)d=rw(xs[j],0,apply(gs[j].name+'_zero',[...gs[j].params,xs[j]]),d);return d})()
 const base=intro(gens(xs,intros(N,baseEq)))
 const priorPt=(()=>{const j=v('point'),z=vec('pointVal');return gens([j,...z],intros(N+1,point(s(n),j,z,ltLe(j,n,s(n),'hyp',use('le_succ',n)))))})()
 const ih=(()=>{const z=vec('priorValue');return invoke(z,S(n,z),R(z),ps,ps.map(()=> 'hyp'),mp(pt(n),'hyp',priorPt))})()
 const last=point(s(n),n,ts,refl(s(n)))
 const next=xs.map((_,i)=>add(ps[i],ts[i]))
 let stepEq=via(add(lhs(ps),lhs(ts)),'ring',add(rhs(ps),rhs(ts)),rw(lhs(ps),rhs(ps),'hyp',rw(lhs(ts),rhs(ts),'hyp','ring')),'ring')
 // First rewrite each total to its actual predecessor + current term.
 for(let j=N-1;j>=0;j--)stepEq=rw(xs[j],next[j],'hyp',stepEq)
 let stepBody=have(R(ps),ih,have(R(ts),last,stepEq))
 for(let j=N-1;j>=0;j--){const g=gs[j];stepBody=peel(g.name,g.params,g.term,n,xs[j],ps[j],ts[j],stepBody,'hyp')}
 const step=intro(gens(xs,intros(N,stepBody)))
 return lemma(key,params,[],all(n,prop(n)),induct(n,base,step))
}
// Sound tail trimming: the instantiated arithmetic relation is zero at every index after g.
export function trimSumLaw(key,params,fold,foldParams,term,g){
 const [n,x,y,u,w,i,z]=vars('tail length x y prefix current i z')
 const tail=()=>{const [i,z]=vars('tail i z');return every([i,z],impl(term(add(g,i),z),eq(z,0)))}
 const prop=n=>{const [x,y]=vars('full prefix');return every([x,y],impl(sum(term,add(g,n),x),sum(term,g,y),eq(x,y)))}
 const base=gens([x,y],intros(2,uniqueSum(fold,foldParams,term,g,x,y,change(t=>sum(term,t,x),add(g,0),g,'ring','hyp'),'hyp')))
 const [U,W]=vars('prefix x y');const ih=invoke([U,W],[sum(term,add(g,n),U),sum(term,g,W)],eq(U,W),[u,y])
 const vv=v('term value'),jj=v('tail index');const last=invoke([jj,vv],[term(add(g,jj),vv)],eq(vv,0),[n,w])
 const step=gens([x,y],intros(2,peel(fold,foldParams,term,add(g,n),x,u,w,via(add(u,w),'hyp',rw(u,y,ih,rw(w,0,last,'ring'))),change(t=>sum(term,t,x),add(g,s(n)),s(add(g,n)),'ring','hyp'))))
 return lemma(key,params,[tail()],all(n,prop(n)),induct(n,base,step))
}
