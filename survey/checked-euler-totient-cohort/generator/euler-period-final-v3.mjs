import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt} from '../tools/order.mjs'
import {entry,cells,divides as dvd,either,prime as Pr} from '../tools/sequence.mjs'
import {sub as Sub,factorial as F,modEq as M,remainder as R,coprime as C,gcd as G,power as Pow,totient as Tot} from '../tools/graphs.mjs'
import {pos,iff,forward,reverse,factor,addCan,dvdLE} from '../tools/divisibility.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {product,peelProduct,multiply} from '../tools/product.mjs'
import {skip,widenSlot,narrowSlot} from '../tools/minor.mjs'
import {permutation,permParts,links,linked,deleted} from '../tools/permutation.mjs'
import {tabulate,tabulated,valid,readValid} from '../tools/tabulate.mjs'
import {mapsInto,maps,injective,inj} from '../tools/finite.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {msym,mtrans,changeM} from '../tools/modular.mjs'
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
import {readR,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {flipC,moveC} from '../tools/coprime.mjs'
import {cProduct,cRight} from '../tools/totient-period.mjs'
const [m,coef,val0,val1]=vars('modulus coefficient firstValue secondValue');
const res=(m,coef)=>(i,r)=>R(mul(coef,i),m,r);
const mask=m=>(i,x)=>and(imp(C(m,i),eq(x,i)),imp(neg(C(m,i)),eq(x,1)));
const tr=(m,coef)=>(i,x)=>{const r=v('residue');return ex(r,and(res(m,coef)(i,r),mask(m)(r,x)))};
const maskTrue=(m,i,x,h='hyp',p='hyp')=>mp(C(m,i),left(imp(neg(C(m,i)),eq(x,1)),h),p);
const maskFalse=(m,i,x,h='hyp',p='hyp')=>mp(neg(C(m,i)),right(imp(C(m,i),eq(x,i)),h),p);
const maskGood=(m,i,p='hyp')=>both(intro('rfl'),intro(absurd(mp(C(m,i),'hyp',p))));
const maskBad=(m,i,p='hyp')=>both(intro(absurd(mp(C(m,i),p,'hyp'))),intro('rfl'));
const maskTotal=(m,i)=>{const x=v('factor');return cases(ex(x,mask(m)(i,x)),C(m,i),witness(i,maskGood(m,i)),witness(1,maskBad(m,i)))};
const maskSame=(m,i,x,y,h='hyp',e='hyp')=>cases(eq(x,y),C(m,i),via(i,maskTrue(m,i,x,h),sym(maskTrue(m,i,y,e))),via(1,maskFalse(m,i,x,h),sym(maskFalse(m,i,y,e))));
const toC=flipC(r,m,moveC(m,mul(coef,i),r,msym(m,r,mul(coef,i),sameRemainder(mul(coef,i),m,r)),cProduct(coef,i,m,flipC(m,coef),flipC(m,i))));
const fromC=flipC(i,m,cRight(coef,i,m,moveC(m,r,mul(coef,i),sameRemainder(mul(coef,i),m,r),flipC(m,r))));
lemma('euler_residue_coprime_iff',[m,coef,i,r],[C(m,coef),res(m,coef)(i,r)],iff(C(m,i),C(m,r)),both(intro(toC),intro(fromC)));
const residue=res(m,coef),maskRel=mask(m),transRel=tr(m,coef);
tabulate('euler_tabulate_residue',[m,coef],residue);
tabulate('euler_tabulate_mask',[m],maskRel);
tabulate('euler_tabulate_transformed',[m,coef],transRel);
const resTotal=gen(i,intro(readR(mul(coef,i),m,r,witness(r,'hyp'))));
const maskAll=gen(i,intro(maskTotal(m,i)));
const transAll=gen(i,intro(readR(mul(coef,i),m,r,obtain(x,mask(m)(r,x),maskTotal(m,r),witness(x,witness(r,both('hyp','hyp')))))));
lemma('euler_residue_table',[m,coef],[],exists([e,f],valid(residue,e,f,m)),tabulated('euler_tabulate_residue',[m,coef],residue,m,resTotal));
lemma('euler_mask_table',[m],[],exists([a,b],valid(maskRel,a,b,m)),tabulated('euler_tabulate_mask',[m],maskRel,m,maskAll));
lemma('euler_transformed_table',[m,coef],[],exists([c,d],valid(transRel,c,d,m)),tabulated('euler_tabulate_transformed',[m,coef],transRel,m,transAll));
const resRange=gens([i,r],intros(2,remBound(mul(coef,i),m,r,'hyp',readValid(residue,e,f,m,i,r))));
const resI=readValid(residue,e,f,m,i,r),resJ=readValid(residue,e,f,m,j,r);
const mulEq=mtrans(m,mul(coef,i),r,mul(coef,j),msym(m,r,mul(coef,i),sameRemainder(mul(coef,i),m,r,resI)),sameRemainder(mul(coef,j),m,r,resJ));
const cancelEq=apply('mod_eq_cancel_coprime',[m,i,j,coef],['hyp',mulEq]);
const resInj=gens([i,j,r],intros(4,apply('nat_mod_eq_eq_of_lt_of_lt',[m,i,j],[cancelEq,'hyp','hyp'])));
lemma('euler_residue_permutation',[m,coef,e,f],[lt(0,m),C(m,coef),valid(residue,e,f,m)],permutation(e,f,m),both(resRange,resInj));
const transAt=(m,coef,i,x,r,body,h='hyp')=>obtain(r,and(res(m,coef)(i,r),mask(m)(r,x)),h,unpack([res(m,coef)(i,r),mask(m)(r,x)],'hyp',body));
const rSame=apply('remainder_unique',[mul(coef,i),m,r,j],['hyp',readValid(residue,e,f,m,i,j)]);
const mappedMask=change(v=>mask(m)(v,x),r,j,rSame,'hyp');
const mappedEq=maskSame(m,j,y,x,readValid(maskRel,a,b,m,j,y,'hyp','hyp'),mappedMask);
const mapped=gens([i,j,x],intros(3,have(lt(j,m),remBound(mul(coef,i),m,j,'hyp',readValid(residue,e,f,m,i,j)),transAt(m,coef,i,x,r,obtain(y,entry(a,b,j,y),readEntry(a,b,j),change(q=>entry(a,b,j,q),y,x,mappedEq,'hyp')),readValid(transRel,c,d,m,i,x)))));
lemma('euler_residue_reorder',[m,coef,a,b,c,d,e,f],[lt(0,m),valid(residue,e,f,m),valid(maskRel,a,b,m),valid(transRel,c,d,m)],reorder(a,b,c,d,e,f,m),mapped);
import {coprimeCount as H} from '../tools/count-graph.mjs'
import {countAt,countsAgree} from '../tools/counting.mjs'
import {emptyCount,ifHit,ifMiss} from '../tools/totient.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
const oneC=m=>reverse(C(m,1),imp('bot','bot'),use('nat_coprime_one_right_iff',m),intro('hyp'));
const maskC=cases(C(m,x),C(m,i),change(v=>C(m,v),i,x,sym(maskTrue(m,i,x)),'hyp'),change(v=>C(m,v),1,x,sym(maskFalse(m,i,x)),oneC(m)));
lemma('euler_mask_factor_coprime',[m,i,x],[mask(m)(i,x)],C(m,x),maskC);
const maskCGoal=n=>imp(le(n,m),all(x,imp(PF(a,b,n,x),C(m,x))));
const maskCBase=intro(gen(x,intro(change(v=>C(m,v),1,x,sym(apply('array_product_zero',[a,b,x])),oneC(m)))));
const maskCIH=invoke([h0],[PF(a,b,n,h0)],C(m,h0),[x0],[],mp(le(n,m),'hyp',weaken(n,m,'hyp')));
const factorC=apply('euler_mask_factor_coprime',[m,n,x1],[readValid(maskRel,a,b,m,n,x1)]);
const maskCStep=intro(gen(x,intro(peelProduct('array_product',[a,b],cells(a,b),n,x,x0,x1,change(v=>C(m,v),mul(x0,x1),x,sym(),flipC(mul(x0,x1),m,cProduct(x0,x1,m,flipC(m,x0,maskCIH),flipC(m,x1,factorC))))))));
lemma('euler_mask_product_coprime',[m,a,b],[valid(maskRel,a,b,m)],all(n,maskCGoal(n)),induct(n,maskCBase,maskCStep));
const resC=(r,p='hyp')=>forward(C(m,i),C(m,r),apply('euler_residue_coprime_iff',[m,coef,i,r]),p);
const resNC=(r,p='hyp')=>intro(mp(C(m,i),p,reverse(C(m,i),C(m,r),apply('euler_residue_coprime_iff',[m,coef,i,r]))));
const hitMod=changeM(m,y,mul(coef,x),r,mul(coef,i),sameRemainder(mul(coef,i),m,r),sym(maskTrue(m,r,y,'hyp',resC(r))),rw(x,i,maskTrue(m,i,x),'rfl'));
// changeM requires source→target equalities r=y and coef*i=coef*x.
const hitMod2=changeM(m,y,mul(coef,x),r,mul(coef,i),sameRemainder(mul(coef,i),m,r),sym(maskTrue(m,r,y,'hyp',resC(r))),rw(x,i,maskTrue(m,i,x),'rfl'));
lemma('euler_transformed_hit',[m,coef,i,x,y],[C(m,coef),C(m,i),mask(m)(i,x),tr(m,coef)(i,y)],M(m,y,mul(coef,x)),transAt(m,coef,i,y,r,hitMod2));
lemma('euler_transformed_miss',[m,coef,i,x,y],[C(m,coef),neg(C(m,i)),mask(m)(i,x),tr(m,coef)(i,y)],and(eq(x,1),eq(y,1)),transAt(m,coef,i,y,r,both(maskFalse(m,i,x),maskFalse(m,r,y,'hyp',resNC(r)))));
const powerGoal=n=>imp(le(n,m),every([t,z,w,x],impl(H(m,n,t),PF(a,b,n,z),PF(c,d,n,w),Pow(coef,t,x),M(m,w,mul(x,z)))));
const countZero=countsAgree(m,0,t,0,'hyp',emptyCount(m));
const powerZero=apply('power_at_zero',[coef,x],[change(v=>Pow(coef,v,x),t,0,countZero,'hyp')]);
const zZero=apply('array_product_zero',[a,b,z]),wZero=apply('array_product_zero',[c,d,w]);
const powerBase=intro(gens([t,z,w,x],intros(4,rw(w,1,wZero,rw(x,1,powerZero,rw(z,1,zZero,changeM(m,1,mul(1,1),1,1,use('nat_mod_eq_refl',m,1),'ring','ring')))))));
const powerIH=invoke([h0,h1,h2,h3],[H(m,n,h0),PF(a,b,n,h1),PF(c,d,n,h2),Pow(coef,h0,h3)],M(m,h2,mul(h3,h1)),[k,x0,y0,e0],[],mp(le(n,m),'hyp',weaken(n,m,'hyp')));
const maskEntry=readValid(maskRel,a,b,m,n,x1),transEntry=readValid(transRel,c,d,m,n,y1);
const transformedHit=apply('euler_transformed_hit',[m,coef,n,x1,y1],['hyp','hyp',maskEntry,transEntry]);
const transformedMiss=apply('euler_transformed_miss',[m,coef,n,x1,y1],['hyp','hyp',maskEntry,transEntry]);
const tHit=ifHit(m,n,k,t),tMiss=ifMiss(m,n,k,t);
const powHit=apply('power_at_succ',[coef,k,e0,x],['hyp',change(v=>Pow(coef,v,x),t,s(k),tHit,'hyp')]);
const powMiss=samePower(coef,k,x,e0,change(v=>Pow(coef,v,x),t,k,tMiss,'hyp'),'hyp');
const hitBoth=apply('nat_mod_eq_mul',[m,y0,mul(e0,x0),y1,mul(coef,x1)],[powerIH,transformedHit]);
const hitTarget=changeM(m,mul(y0,y1),mul(mul(e0,coef),mul(x0,x1)),mul(y0,y1),mul(mul(e0,x0),mul(coef,x1)),hitBoth,'ring','ring');
const yesStep=rw(w,mul(y0,y1),'hyp',rw(z,mul(x0,x1),'hyp',rw(x,mul(e0,coef),powHit,hitTarget)));
const missCore=changeM(m,mul(y0,1),mul(e0,mul(x0,1)),y0,mul(e0,x0),powerIH,'ring','ring');
const noStep=unpack([eq(x1,1),eq(y1,1)],transformedMiss,rw(w,mul(y0,y1),'hyp',rw(z,mul(x0,x1),'hyp',rw(x,e0,powMiss,rw(x1,1,'hyp',rw(y1,1,'hyp',missCore))))));
const powerStep=intro(gens([t,z,w,x],intros(4,countAt(m,n,k,readPower(coef,k,e0,peelProduct('array_product',[a,b],cells(a,b),n,z,x0,x1,peelProduct('array_product',[c,d],cells(c,d),n,w,y0,y1,cases(M(m,w,mul(x,z)),C(m,n),yesStep,noStep))))))));
lemma('euler_mask_power_product',[m,coef,a,b,c,d],[C(m,coef),valid(maskRel,a,b,m),valid(transRel,c,d,m)],all(n,powerGoal(n)),induct(n,powerBase,powerStep));
const maskCGoalAt=n=>{const z=v('product');return imp(le(n,m),all(z,imp(PF(a,b,n,z),C(m,z))))};
const powerGoalAt=n=>{const [t,z,w,x]=vars('count product trans power');return imp(le(n,m),every([t,z,w,x],impl(H(m,n,t),PF(a,b,n,z),PF(c,d,n,w),Pow(coef,t,x),M(m,w,mul(x,z)))))};
// The full finite residue permutation has the same product; cancel the coprime original product.
const fullPerm=apply('euler_residue_permutation',[m,coef,e,f]);
const fullReorder=apply('euler_residue_reorder',[m,coef,a,b,c,d,e,f]);
const fullEq=invoke([h0,h1,h2,h3,h4,h5,l,k],[permutation(h4,h5,m),reorder(h0,h1,h2,h3,h4,h5,m),PF(h0,h1,m,l),PF(h2,h3,m,k)],eq(l,k),[a,b,c,d,e,f,z,w],[fullPerm,fullReorder,'hyp','hyp'],spec(n,permGoal(n),m,use('euler_array_product_permutation')));
const fullC=invoke([h0],[PF(a,b,m,h0)],C(m,h0),[z],[],mp(le(m,m),spec(n,maskCGoalAt(n),m,apply('euler_mask_product_coprime',[m,a,b])),refl(m)));
const powerRel=invoke([h0,h1,h2,h3],[H(m,m,h0),PF(a,b,m,h1),PF(c,d,m,h2),Pow(coef,h0,h3)],M(m,h2,mul(h3,h1)),[t,z,w,x],[],mp(le(m,m),spec(n,powerGoalAt(n),m,apply('euler_mask_power_product',[m,coef,a,b,c,d])),refl(m)));
const cancelM=changeM(m,mul(z,1),mul(z,x),w,mul(x,z),powerRel,via(z,sym(fullEq),'ring'),'ring');
const cancelOut=msym(m,1,x,apply('mod_eq_cancel_coprime',[m,1,x,z],[fullC,cancelM]));
const allTables=obtainAll([a,b],valid(maskRel,a,b,m),apply('euler_mask_table',[m]),obtainAll([c,d],valid(transRel,c,d,m),apply('euler_transformed_table',[m,coef]),obtainAll([e,f],valid(residue,e,f,m),apply('euler_residue_table',[m,coef]),obtain(z,PF(a,b,m,z),use('array_product_total',a,b,m),obtain(w,PF(c,d,m,w),use('array_product_total',c,d,m),cancelOut)))));
lemma('euler_totient_power',[m,coef,t,x],[lt(0,m),C(m,coef),Tot(m,t),Pow(coef,t,x)],M(m,x,1),allTables);
import {sumPower,zeroPower,setPower} from '../tools/power.mjs'
import {readQ,identity} from '../tools/mod-order.mjs'
// Totient theorem also has the original modulus-zero branch (totient 0 = 0).
const zeroTot=countsAgree(0,0,t,0,change(q=>Tot(q,t),m,0,'hyp','hyp'),emptyCount(0));
const zeroEuler=changeM(m,x,1,1,1,use('nat_mod_eq_refl',m,1),sym(zeroPower(coef,x,change(q=>Pow(coef,q,x),t,0,zeroTot,'hyp'))),'ring');
const nonzeroEuler=apply('euler_totient_power',[m,coef,t,x],[pos(m),'hyp','hyp','hyp']);
lemma('euler_totient_all',[m,coef,t,x],[C(m,coef),Tot(m,t),Pow(coef,t,x)],M(m,x,1),cases(M(m,x,1),eq(m,0),zeroEuler,nonzeroEuler));
const addP=sumPower(coef,k,t,x,z,'hyp','hyp');
const addEq=samePower(coef,add(k,t),y,mul(x,z),'hyp',addP);
const addCongr=apply('nat_mod_eq_mul_left',[m,z,1,x]);
lemma('euler_add_period',[m,coef,t,k,z,x,y],[M(m,z,1),Pow(coef,t,z),Pow(coef,k,x),Pow(coef,add(k,t),y)],M(m,y,x),changeM(m,y,x,mul(x,z),mul(x,1),addCongr,sym(addEq),'ring'));
const periodGoal=l=>all(y,imp(Pow(coef,add(k,mul(l,t)),y),M(m,y,x)));
const periodBase=gen(y,intro(changeM(m,y,x,x,x,use('nat_mod_eq_refl',m,x),samePower(coef,k,x,y,'hyp',setPower(coef,add(k,mul(0,t)),k,y,'ring')),'ring')));
const prevExp=add(k,mul(l,t));
const periodIH=invoke([h0],[Pow(coef,prevExp,h0)],M(m,h0,x),[u]);
const periodStep=gen(y,intro(readPower(coef,prevExp,u,mtrans(m,y,u,x,apply('euler_add_period',[m,coef,t,prevExp,z,u,y],['hyp','hyp','hyp',setPower(coef,add(k,mul(s(l),t)),add(prevExp,t),y,'ring')]),periodIH))));
lemma('euler_multiple_period',[m,coef,t,k,z,x],[M(m,z,1),Pow(coef,t,z),Pow(coef,k,x)],all(l,periodGoal(l)),induct(l,periodBase,periodStep));
const trueEuler=apply('euler_totient_all',[m,coef,t,z]);
const reduceExp=via(add(mul(t,q),r),sym(identity(k,t,q,r)),'ring');
const reducePeriod=invoke([h0],[Pow(coef,add(r,mul(q,t)),h0)],M(m,h0,y),[x],[setPower(coef,k,add(r,mul(q,t)),x,reduceExp)],spec(l,all(h0,imp(Pow(coef,add(r,mul(l,t)),h0),M(m,h0,y))),q,apply('euler_multiple_period',[m,coef,t,r,z,y],[trueEuler,'hyp','hyp'])));
lemma('euler_power_reduction',[m,coef,t,k,r,z,x,y],[C(m,coef),Tot(m,t),R(k,t,r),Pow(coef,t,z),Pow(coef,k,x),Pow(coef,r,y)],M(m,x,y),readQ(k,t,q,reducePeriod));
const names=['beta_append','euler_totient_all','euler_add_period','euler_multiple_period','euler_power_reduction'];
lemma('scope_euler_period',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))));
const proof=request('scope_euler_period'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial?.issues?.map(i=>({reason:i.reason,path:i.path}))??r.trial));process.exitCode=1}else{saveResult(r,'.work/euler-period-checked');console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
