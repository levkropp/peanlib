import '../../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases} from '../../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt} from '../../tools/order.mjs'
import {entry,cells,divides as dvd,either,prime as Pr} from '../../tools/sequence.mjs'
import {sub as Sub,factorial as F,modEq as M,remainder as R,coprime as C,gcd as G,power as Pow,totient as Tot} from '../../tools/graphs.mjs'
import {pos,iff,forward,reverse,factor,addCan,dvdLE} from '../../tools/divisibility.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {product,peelProduct,multiply} from '../../tools/product.mjs'
import {skip,widenSlot,narrowSlot} from '../../tools/minor.mjs'
import {permutation,permParts,links,linked,deleted} from '../../tools/permutation.mjs'
import {tabulate,tabulated,valid,readValid} from '../../tools/tabulate.mjs'
import {mapsInto,maps,injective,inj} from '../../tools/finite.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {msym,mtrans,changeM} from '../../tools/modular.mjs'
const [a,b,c,d,n,i,j,t,r,x,y,z,u,w,v0,x0,x1,y0,y1,h0,h1,h2,h3,h4,h5,e,f,g,h,p,q,k,l,A,B,C0,D0]=vars('a b c d n i j t r x y z u w v x0 x1 y0 y1 h0 h1 h2 h3 h4 h5 e f g h p q k l arrayA strideA arrayB strideB');
const PF=(a,b,n,z)=>product(cells(a,b),n,z);
const same=(a,b,c,d,n)=>{const [i,x]=vars('index value');return every([i,x],impl(lt(i,n),entry(c,d,i,x),entry(a,b,i,x)))};
const sameAt=(a,b,c,d,n,i,x,hi='hyp',ent='hyp',proof='hyp')=>{const [j,y]=vars('index value');return invoke([j,y],[lt(j,n),entry(c,d,j,y)],entry(a,b,j,y),[i,x],[hi,ent],proof)};
const restrictSame=(a,b,c,d,n)=>{const [i,z]=vars('index value');return gens([i,z],intros(2,sameAt(a,b,c,d,s(n),i,z,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))};
const sameGoal=n=>{const [a,b,c,d,x,y]=vars('a b c d x y');return every([a,b,c,d,x,y],impl(same(a,b,c,d,n),PF(a,b,n,x),PF(c,d,n,y),eq(x,y)))};
const sameIH=invoke([h0,h1,h2,h3,h4,h5],[same(h0,h1,h2,h3,n),PF(h0,h1,n,h4),PF(h2,h3,n,h5)],eq(h4,h5),[a,b,c,d,x0,y0],[restrictSame(a,b,c,d,n),'hyp','hyp']);
const sameBase=gens([a,b,c,d,x,y],intros(3,via(1,apply('array_product_zero',[a,b,x]),sym(apply('array_product_zero',[c,d,y])))));
const sameLast=sameEntry(a,b,n,x1,y1,'hyp',sameAt(a,b,c,d,s(n),n,y1,refl(s(n))));
const sameStep=gens([a,b,c,d,x,y],intros(3,peelProduct('array_product',[a,b],cells(a,b),n,x,x0,x1,peelProduct('array_product',[c,d],cells(c,d),n,y,y0,y1,rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp',rw(x0,y0,sameIH,rw(x1,y1,sameLast,'rfl'))))))));
lemma('euler_array_product_same',[],[],all(n,sameGoal(n)),induct(n,sameBase,sameStep));
const del=(a,b,c,d,n,t)=>{const [i,u,x]=vars('index source value');return every([i,u,x],impl(lt(i,n),skip(t,i,u),entry(c,d,i,x),entry(a,b,u,x)))};
const delAt=(a,b,c,d,n,t,i,u,x,hi='hyp',sk='hyp',en='hyp',proof='hyp')=>{const [j,v,y]=vars('index source value');return invoke([j,v,y],[lt(j,n),skip(t,j,v),entry(c,d,j,y)],entry(a,b,v,y),[i,u,x],[hi,sk,en],proof)};
const restrictDel=(a,b,c,d,n,t)=>{const [i,u,z]=vars('index source value');return gens([i,u,z],intros(3,delAt(a,b,c,d,s(n),t,i,u,z,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))};
const skipLow=(t,i,d='hyp')=>both(intro('rfl'),intro(absurd(conflict(i,t,d,'hyp'))));
const skipHigh=(t,i,d='hyp')=>both(intro(absurd(conflict(i,t,'hyp',d))),intro('rfl'));
const delGoal=n=>{const [a,b,c,d,t,v,x,y]=vars('a b c d pivot factor x y');return every([a,b,c,d,t,v,x,y],impl(le(t,n),entry(a,b,t,v),del(a,b,c,d,n,t),PF(a,b,s(n),x),PF(c,d,n,y),eq(x,mul(v,y))))};
const delBase=gens([a,b,c,d,t,v0,x,y],intros(5,have(eq(t,0),eqLE(t,0,'hyp',zero(t)),peelProduct('array_product',[a,b],cells(a,b),0,x,x0,x1,
  rw(x,mul(x0,x1),'hyp',rw(x0,1,apply('array_product_zero',[a,b,x0]),rw(y,1,apply('array_product_zero',[c,d,y]),rw(x1,v0,sameEntry(a,b,0,x1,v0,'hyp',change(j=>entry(a,b,j,v0),t,0,'hyp','hyp')),'ring'))))))));
const lastSame=gens([i,z],intros(2,delAt(a,b,c,d,s(n),t,i,i,z,'hyp',skipLow(t,i,change(v=>lt(i,v),s(n),t,sym(),'hyp')))));
const sameEq=invoke([h0,h1,h2,h3,h4,h5],[same(h0,h1,h2,h3,s(n)),PF(h0,h1,s(n),h4),PF(h2,h3,s(n),h5)],eq(h4,h5),[a,b,c,d,x0,y],[lastSame,'hyp','hyp'],spec(h2,sameGoal(h2),s(n),use('euler_array_product_same')));
const lastCase=peelProduct('array_product',[a,b],cells(a,b),s(n),x,x0,x1,
  rw(x,mul(x0,x1),'hyp',rw(x0,y,sameEq,rw(x1,v0,sameEntry(a,b,s(n),x1,v0,'hyp',change(j=>entry(a,b,j,v0),t,s(n),'hyp','hyp')),'ring'))));
const tBound=strict(t,s(n),'hyp',intro(mp(eq(t,s(n)),'hyp','hyp'))); // lt t (n+1) means t≤n
const delIH=invoke([h0,h1,h2,h3,h4,h5,l,k],[le(h4,n),entry(h0,h1,h4,h5),del(h0,h1,h2,h3,n,h4),PF(h0,h1,s(n),l),PF(h2,h3,n,k)],eq(l,mul(h5,k)),[a,b,c,d,t,v0,x0,y0],[unsucc(t,n,tBound),'hyp',restrictDel(a,b,c,d,n,t),'hyp','hyp']);
const lastEq=sameEntry(a,b,s(n),x1,y1,'hyp',delAt(a,b,c,d,s(n),t,n,s(n),y1,refl(s(n)),skipHigh(t,n,unsucc(t,n,tBound))));
const earlierCase=peelProduct('array_product',[a,b],cells(a,b),s(n),x,x0,x1,peelProduct('array_product',[c,d],cells(c,d),n,y,y0,y1,
  rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp',rw(x0,mul(v0,y0),delIH,rw(x1,y1,lastEq,'ring'))))));
const delStep=gens([a,b,c,d,t,v0,x,y],intros(5,cases(eq(x,mul(v0,y)),eq(t,s(n)),lastCase,earlierCase)));
lemma('euler_array_product_delete',[],[],all(n,delGoal(n)),induct(n,delBase,delStep));
const [p0,p1,q0,q1,z0,z1,e0,e1,f0,f1]=vars('perm code stride minor code stride z0 z1 e0 e1 f0 f1');
const minorVal=(a,b,t)=>(i,x)=>{const u=v('source');return ex(u,and(skip(t,i,u),entry(a,b,u,x)))};
const minorRel=minorVal(a,b,t);
tabulate('euler_array_minor_tabulate',[a,b,t],minorRel);
const minorTotal=gen(i,intro(obtain(u,skip(t,i,u),use('minor_index_total',t,i),obtain(x,entry(a,b,u,x),readEntry(a,b,u),witness(x,witness(u,both('hyp','hyp')))))));
const minorDel=gens([i,u,x],intros(3,obtain(w,and(skip(t,i,w),entry(a,b,w,x)),readValid(minorRel,c,d,n,i,x),unpack([skip(t,i,w),entry(a,b,w,x)],'hyp',change(q=>entry(a,b,q,x),w,u,apply('minor_index_unique',[t,i,w,u]),'hyp')))));
lemma('euler_array_delete_exists',[a,b,t,n],[],exists([c,d],del(a,b,c,d,n,t)),obtainAll([c,d],valid(minorRel,c,d,n),tabulated('euler_array_minor_tabulate',[a,b,t],minorRel,n,minorTotal),witnesses([c,d],minorDel)));
const reorder=(a,b,c,d,e,f,n)=>{const [i,j,x]=vars('index source value');return every([i,j,x],impl(lt(i,n),entry(e,f,i,j),entry(c,d,i,x),entry(a,b,j,x)))};
const reorderAt=(a,b,c,d,e,f,n,i,j,x,hi='hyp',ep='hyp',ev='hyp',h='hyp')=>{const [u,v,z]=vars('index source value');return invoke([u,v,z],[lt(u,n),entry(e,f,u,v),entry(c,d,u,z)],entry(a,b,v,z),[i,j,x],[hi,ep,ev],h)};
const newEntry=delAt(a,b,A,B,n,r,j,u,y,'hyp','hyp','hyp');
const originalEntry=reorderAt(a,b,c,d,e,f,s(n),i,u,x,ltLe(i,n,s(n),'hyp',use('le_succ',n)));
const matchValue=sameEntry(a,b,u,y,x,newEntry,originalEntry);
const newMapped=change(v=>entry(A,B,j,v),y,x,matchValue,'hyp');
const jBound=maps(p0,p1,n,n,i,j,'hyp','hyp');
const link=linked(e,f,p0,p1,n,n,r,i,j,i,u,'hyp','hyp',skipLow(n,i),'hyp','hyp');
const minorMapped=gens([i,j,x],intros(3,have(lt(j,n),jBound,obtain(u,entry(e,f,i,u),readEntry(e,f,i),have(skip(r,j,u),link,obtain(y,entry(A,B,j,y),readEntry(A,B,j),newMapped))))));
lemma('euler_reorder_minor',[a,b,c,d,e,f,A,B,p0,p1,n,r],[del(a,b,A,B,n,r),links(e,f,p0,p1,n,n,r),permutation(p0,p1,n),reorder(a,b,c,d,e,f,s(n))],reorder(A,B,c,d,p0,p1,n),unpack(permParts(p0,p1,n),'hyp',minorMapped));
const permGoal=n=>{const [a,b,c,d,e,f,x,y]=vars('a b c d e f x y');return every([a,b,c,d,e,f,x,y],impl(permutation(e,f,n),reorder(a,b,c,d,e,f,n),PF(a,b,n,x),PF(c,d,n,y),eq(x,y)))};
const permBase=gens([a,b,c,d,e,f,x,y],intros(4,via(1,apply('array_product_zero',[a,b,x]),sym(apply('array_product_zero',[c,d,y])))));
const permIH=invoke([h0,h1,h2,h3,h4,h5,l,k],[permutation(h4,h5,n),reorder(h0,h1,h2,h3,h4,h5,n),PF(h0,h1,n,l),PF(h2,h3,n,k)],eq(l,k),[A,B,c,d,p0,p1,z0,y0],['hyp',apply('euler_reorder_minor',[a,b,c,d,e,f,A,B,p0,p1,n,r]),'hyp','hyp']);
const oldProd=invoke([h0,h1,h2,h3,h4,h5,l,k],[le(h4,n),entry(h0,h1,h4,h5),del(h0,h1,h2,h3,n,h4),PF(h0,h1,s(n),l),PF(h2,h3,n,k)],eq(l,mul(h5,k)),[a,b,A,B,r,v0,x,z0],[],spec(h2,delGoal(h2),n,use('euler_array_product_delete')));
const lastMap=reorderAt(a,b,c,d,e,f,s(n),n,r,y1,refl(s(n)));
const sameLastValue=sameEntry(a,b,r,v0,y1,'hyp',lastMap);
const finalEq=rw(x,mul(v0,z0),oldProd,rw(y,mul(y0,y1),'hyp',rw(z0,y0,permIH,rw(v0,y1,sameLastValue,'ring'))));
const delPerm=apply('perm_delete',[e,f,n,n,r],[refl(n),'hyp','hyp','hyp']);
const permMapped=obtainAll([p0,p1],and(permutation(p0,p1,n),deleted(e,f,p0,p1,n,n,r)),delPerm,unpack([permutation(p0,p1,n),deleted(e,f,p0,p1,n,n,r)],'hyp',unpack([entry(e,f,n,r),links(e,f,p0,p1,n,n,r)],'hyp',obtain(z0,PF(A,B,n,z0),use('array_product_total',A,B,n),finalEq))));
const obtainMinor=obtainAll([A,B],del(a,b,A,B,n,r),apply('euler_array_delete_exists',[a,b,r,n]),permMapped);
const rBound=unsucc(r,n,maps(e,f,s(n),s(n),n,r,refl(s(n))));
const permStep=gens([a,b,c,d,e,f,x,y],intros(4,unpack(permParts(e,f,s(n)),'hyp',obtain(r,entry(e,f,n,r),readEntry(e,f,n),have(le(r,n),rBound,obtain(v0,entry(a,b,r,v0),readEntry(a,b,r),peelProduct('array_product',[c,d],cells(c,d),n,y,y0,y1,obtainMinor)))))));
lemma('euler_array_product_permutation',[],[],all(n,permGoal(n)),induct(n,permBase,permStep));
import {readR,remBound,sameRemainder} from '../../tools/mod-order.mjs'

export {PF,reorder,permGoal,same,sameGoal,del,delAt,delGoal,restrictDel,skipLow,skipHigh}
