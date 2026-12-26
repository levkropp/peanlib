import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as Cell,cells,prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {factorLeft,factorRight} from '../../tools/scaling.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {product,multiply,peelProduct} from '../../tools/product.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
import {skip,widenSlot,narrowSlot} from '../../tools/minor.mjs'
import {PF,same,del,delAt,delGoal,skipLow,skipHigh} from './euler-delete-support.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1';process.env.LEGENDRE_RESIDUE_LIB='1';process.env.SIGNED_JACOBI_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {S,Row,J,Good}=await import('./jacobi-signed-mul.mjs')
process.env.JACOBI_HITS_LIB='1';await import('./jacobi-prime-hits-support.mjs')
const [a,A,c,d,e,f,C,D,n,m,k,i,j,t,p,q,r,x,y,z,u,v0,w,x0,x1,y0,y1,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]=vars('a A c d e f C D n m k i j t p q r x y z u v w x0 x1 y0 y1 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9')
const peelJ=(a,A,c,d,n,z,x,y,body)=>peelProduct('scope_signed_jacobi_product',[a,A,c,d],Row(a,A,c,d),n,z,x,y,body)
const openRow=(a,A,c,d,i,x,p,body)=>obtain(p,and(Cell(c,d,i,p),S(p,a,A,x)),'hyp',unpack([Cell(c,d,i,p),S(p,a,A,x)],'hyp',body))
const rowUniq=(a,A,c,d,i,x,y)=>openRow(a,A,c,d,i,x,p,openRow(a,A,c,d,i,y,q,
 have(S(p,a,A,y),change(h=>S(h,a,A,y),q,p,sameEntry(c,d,i,q,p),'hyp'),apply('scope_signed_jacobi_row_unique',[p,a,A,x,y]))))
const sameAt=(c,d,e,f,n,i,x,hi='hyp',ent='hyp',proof='hyp')=>invoke([h0,h1],[lt(h0,n),Cell(e,f,h0,h1)],Cell(c,d,h0,h1),[i,x],[hi,ent],proof)
const restrictSame=(c,d,e,f,n)=>gens([i,j],intros(2,sameAt(c,d,e,f,s(n),i,j,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
const rowSame=(c,d,e,f,n,i,x,y,hi='hyp')=>openRow(a,A,c,d,i,x,p,openRow(a,A,e,f,i,y,q,
 have(Cell(c,d,i,q),sameAt(c,d,e,f,n,i,q,hi),have(S(p,a,A,y),change(h=>S(h,a,A,y),q,p,sameEntry(c,d,i,q,p),'hyp'),
 apply('scope_signed_jacobi_row_unique',[p,a,A,x,y])))))
const rowDel=(c,d,e,f,n,t,i,j,x,y,hi='hyp',sk='hyp')=>{const [P,Q]=vars('oldFactor newFactor')
 return openRow(a,A,c,d,j,x,P,openRow(a,A,e,f,i,y,Q,
 have(Cell(c,d,j,Q),delAt(c,d,e,f,n,t,i,j,Q,hi,sk),have(S(P,a,A,y),change(h=>S(h,a,A,y),Q,P,sameEntry(c,d,j,Q,P),'hyp'),
 apply('scope_signed_jacobi_row_unique',[P,a,A,x,y])))))}
const sameHs=(c,d,e,f,n,x,y)=>[same(c,d,e,f,n),J(a,A,c,d,n,x),J(a,A,e,f,n,y)]
const sg=n=>{const [c,d,e,f,x,y]=vars('bound c d e f x y'.slice(6));return every([c,d,e,f,x,y],impl(...sameHs(c,d,e,f,n,x,y),eq(x,y)))}
const sameBase=gens([c,d,e,f,x,y],intros(3,via(1,apply('scope_signed_jacobi_product_zero',[a,A,c,d,x]),sym(apply('scope_signed_jacobi_product_zero',[a,A,e,f,y])))))
const sameIH=invoke([h0,h1,h2,h3,h4,h5],sameHs(h0,h1,h2,h3,n,h4,h5),eq(h4,h5),[c,d,e,f,x0,y0],[restrictSame(c,d,e,f,n),'hyp','hyp'])
const lastEq=rowSame(c,d,e,f,s(n),n,x1,y1,refl(s(n)))
const sameStep=gens([c,d,e,f,x,y],intros(3,peelJ(a,A,c,d,n,x,x0,x1,peelJ(a,A,e,f,n,y,y0,y1,rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp',rw(x0,y0,sameIH,rw(x1,y1,lastEq,'rfl'))))))))
lemma('scope_signed_jacobi_same',[a,A],[],all(n,sg(n)),induct(n,sameBase,sameStep))
const pivotEq=(c,d,t,p,v0,k,x)=>openRow(a,A,c,d,k,x,q,
 have(Cell(c,d,k,p),change(i=>Cell(c,d,i,p),t,k,'hyp','hyp'),
 have(S(q,a,A,v0),change(i=>S(i,a,A,v0),p,q,sameEntry(c,d,k,p,q),'hyp'),apply('scope_signed_jacobi_row_unique',[q,a,A,x,v0]))))
const dh=(c,d,e,f,n,t,p,v0,x,y)=>[le(t,n),Cell(c,d,t,p),S(p,a,A,v0),del(c,d,e,f,n,t),J(a,A,c,d,s(n),x),J(a,A,e,f,n,y)]
const dg=n=>every([c,d,e,f,t,p,v0,x,y],impl(...dh(c,d,e,f,n,t,p,v0,x,y),eq(x,mul(v0,y))))
const delBase=gens([c,d,e,f,t,p,v0,x,y],intros(6,have(eq(t,0),eqLE(t,0,'hyp',zero(t)),peelJ(a,A,c,d,0,x,x0,x1,
 rw(x,mul(x0,x1),'hyp',rw(x0,1,apply('scope_signed_jacobi_product_zero',[a,A,c,d,x0]),rw(y,1,apply('scope_signed_jacobi_product_zero',[a,A,e,f,y]),rw(x1,v0,pivotEq(c,d,t,p,v0,0,x1),'ring'))))))))
const lastSame=gens([i,j],intros(2,delAt(c,d,e,f,s(n),t,i,i,j,'hyp',skipLow(t,i,change(v=>lt(i,v),s(n),t,sym(),'hyp')))))
const sameEq=invoke([h0,h1,h2,h3,h4,h5],sameHs(h0,h1,h2,h3,s(n),h4,h5),eq(h4,h5),[c,d,e,f,x0,y],[lastSame,'hyp','hyp'],spec(h2,sg(h2),s(n),use('scope_signed_jacobi_same',a,A)))
const rightCase=peelJ(a,A,c,d,s(n),x,x0,x1,rw(x,mul(x0,x1),'hyp',rw(x0,y,sameEq,rw(x1,v0,pivotEq(c,d,t,p,v0,s(n),x1),'ring'))))
const tBound=strict(t,s(n),'hyp',intro(mp(eq(t,s(n)),'hyp','hyp')))
const restrictD=gens([i,j,k],intros(3,delAt(c,d,e,f,s(n),t,i,j,k,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
const delIH=invoke([h0,h1,h2,h3,h4,h5,h6,h7,h8],dh(h0,h1,h2,h3,n,h4,h5,h6,h7,h8),eq(h7,mul(h6,h8)),[c,d,e,f,t,p,v0,x0,y0],
 [unsucc(t,n,tBound),'hyp','hyp',restrictD,'hyp','hyp'])
const lastDel=rowDel(c,d,e,f,s(n),t,n,s(n),x1,y1,refl(s(n)),skipHigh(t,n,unsucc(t,n,tBound)))
const leftCase=peelJ(a,A,c,d,s(n),x,x0,x1,peelJ(a,A,e,f,n,y,y0,y1,rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp',rw(x0,mul(v0,y0),delIH,rw(x1,y1,lastDel,'ring'))))))
const delStep=gens([c,d,e,f,t,p,v0,x,y],intros(6,cases(eq(x,mul(v0,y)),eq(t,s(n)),rightCase,leftCase)))
lemma('scope_signed_jacobi_delete',[a,A],[],all(n,dg(n)),induct(n,delBase,delStep))
const goodAt=(c,d,n,i,p,hi='hyp',ent='hyp',proof='hyp')=>invoke([h0,h1],[lt(h0,n),Cell(c,d,h0,h1)],Pr(h1),[i,p],[hi,ent],proof)
const goodDel=gens([i,p],intros(2,obtain(j,skip(t,i,j),use('minor_index_total',t,i),
 goodAt(c,d,s(n),j,p,widenSlot(t,i,j,n),delAt(c,d,e,f,n,t,i,j,p)))))
lemma('scope_prime_array_good_delete',[c,d,e,f,n,t],[le(t,n),Good(c,d,s(n)),del(c,d,e,f,n,t)],Good(e,f,n),goodDel)
const F=(c,d,n,z)=>PF(c,d,n,z)
const factorOneNo=peelProduct('array_product',[c,d],cells(c,d),k,1,u,p,
 have(Pr(p),goodAt(c,d,s(k),k,p,refl(s(k))),
 mp(eq(p,1),apply('nat_prime_ne_one',[p]),apply('dvd_one',[p],[change(v=>dvd(p,v),mul(u,p),1,sym(),factorRight(u,p))]))))
const lengthOneNonzero=obtain(k,eq(n,s(k)),posPred(n,pos(n)),
 have(Good(c,d,s(k)),change(t=>Good(c,d,t),n,s(k),'hyp','hyp'),have(F(c,d,s(k),1),change(t=>F(c,d,t,1),n,s(k),'hyp','hyp'),factorOneNo)))
lemma('scope_prime_array_one_length',[c,d,n],[Good(c,d,n),F(c,d,n,1)],eq(n,0),cases(eq(n,0),eq(n,0),'hyp',absurd(lengthOneNonzero)))
const UHs=(c,d,e,f,n,m,N,x,y)=>[Good(c,d,n),Good(e,f,m),F(c,d,n,N),F(e,f,m,N),J(a,A,c,d,n,x),J(a,A,e,f,m,y)]
const ug=n=>{const [c,d,e,f,m,N,x,y]=vars('c d e f m N x y');return every([c,d,e,f,m,N,x,y],impl(...UHs(c,d,e,f,n,m,N,x,y),eq(x,y)))}
const uBase=gens([c,d,e,f,m,z,x,y],intros(6,have(eq(z,1),apply('array_product_zero',[c,d,z]),
 have(F(e,f,m,1),change(t=>F(e,f,m,t),z,1,'hyp','hyp'),
 have(eq(m,0),apply('scope_prime_array_one_length',[e,f,m]),via(1,apply('scope_signed_jacobi_product_zero',[a,A,c,d,x]),
 sym(apply('scope_signed_jacobi_product_zero',[a,A,e,f,y],[change(t=>J(a,A,e,f,t,y),m,0,'hyp','hyp')]))))))))
const Hit=(P,n,p)=>{const [i,t]=vars('i0 t0');return exists([i,t],conj(lt(i,n),P(i,t),dvd(p,t)))}
const [mn,mv]=vars('mn mv')
const primeHit=invoke([mn,mv],[F(e,f,mn,mv)],iff(dvd(p,mv),Hit(cells(e,f),mn,p)),[m,z],['hyp'],apply('array_product_prime_hits',[e,f,p]))
const pDiv=change(t=>dvd(p,t),mul(u,p),z,sym(),factorRight(u,p))
const hitProof=forward(dvd(p,z),Hit(cells(e,f),m,p),primeHit,pDiv)
const qPrime=goodAt(e,f,m,i,q)
const qEq=forward(dvd(p,q),eq(q,p),apply('nat_prime_dvd_iff_eq',[q,p],['hyp',apply('nat_prime_ne_one',[p])]))
const mPositive=leLt(0,i,m,zero(i))
const oldProd=invoke([h0,h1,h2,h3,h4,h5,h6,h7],[le(h4,k),Cell(h0,h1,h4,h5),del(h0,h1,h2,h3,k,h4),F(h0,h1,s(k),h6),F(h2,h3,k,h7)],eq(h6,mul(h5,h7)),
 [e,f,C,D,i,p,z,w],[],spec(mn,delGoal(mn),k,use('euler_array_product_delete')))
const oldJ=invoke([h0,h1,h2,h3,h4,h5,h6,h7,h8],dh(h0,h1,h2,h3,k,h4,h5,h6,h7,h8),eq(h7,mul(h6,h8)),
 [e,f,C,D,i,p,x1,y,y0],[],spec(mn,(()=>{const [c,d,e,f,t,p,v0,x,y]=vars('c d e f t p value x y');return every([c,d,e,f,t,p,v0,x,y],impl(...dh(c,d,e,f,mn,t,p,v0,x,y),eq(x,mul(v0,y))))})(),k,use('scope_signed_jacobi_delete',a,A)))
// Write the actual product equalities instead of relying on arithmetic reconstruction.
const uIH=invoke([h0,h1,h2,h3,h4,h5,h6,h7],UHs(h0,h1,h2,h3,n,h4,h5,h6,h7),eq(h6,h7),
 [c,d,C,D,k,u,x0,y0],[apply('scope_signed_jacobi_good_prefix',[c,d,n]),apply('scope_prime_array_good_delete',[e,f,C,D,k,i]),'hyp',
 change(t=>F(C,D,k,t),w,u,sym(),'hyp'),'hyp','hyp'])
const sameResult=rw(x,mul(x0,x1),'hyp',rw(y,mul(x1,y0),'hyp',rw(x0,y0,uIH,'ring')))
const end=obtain(w,F(C,D,k,w),use('array_product_total',C,D,k),obtain(y0,J(a,A,C,D,k,y0),use('scope_signed_jacobi_product_total',a,A,C,D,k),
 have(eq(z,mul(p,w)),oldProd,have(eq(u,w),mulCancel(u,w,p,via(z,sym(),mul(p,w),'hyp','ring'),apply('nat_prime_ne_zero',[p])),
 have(eq(y,mul(x1,y0)),oldJ,sameResult)))))
const delMinor=obtainAll([C,D],del(e,f,C,D,k,i),apply('euler_array_delete_exists',[e,f,i,k]),end)
const otherSucc=obtain(k,eq(m,s(k)),posPred(m,mPositive),
 have(le(i,k),unsucc(i,k,change(v=>lt(i,v),m,s(k),'hyp','hyp')),
 have(Good(e,f,s(k)),change(v=>Good(e,f,v),m,s(k),'hyp','hyp'),
 have(F(e,f,s(k),z),change(v=>F(e,f,v,z),m,s(k),'hyp','hyp'),
 have(J(a,A,e,f,s(k),y),change(v=>J(a,A,e,f,v,y),m,s(k),'hyp','hyp'),delMinor)))))
const onHit=obtainAll([i,q],conj(lt(i,m),Cell(e,f,i,q),dvd(p,q)),hitProof,unpack([lt(i,m),Cell(e,f,i,q),dvd(p,q)],'hyp',
 have(Pr(q),qPrime,have(eq(q,p),qEq,have(Cell(e,f,i,p),change(v=>Cell(e,f,i,v),q,p,'hyp','hyp'),otherSucc)))))
const signedLast=openRow(a,A,c,d,n,x1,r,have(S(p,a,A,x1),change(v=>S(v,a,A,x1),r,p,sameEntry(c,d,n,r,p),'hyp'),onHit))
const uStep=gens([c,d,e,f,m,z,x,y],intros(6,peelProduct('array_product',[c,d],cells(c,d),n,z,u,p,
 have(Pr(p),goodAt(c,d,s(n),n,p,refl(s(n))),peelJ(a,A,c,d,n,x,x0,x1,signedLast)))))
lemma('scope_signed_jacobi_unique',[a,A],[],all(n,ug(n)),induct(n,uBase,uStep))
const [G,H,kk,tt,v1,w1,w2,z0,z1,z2,z3,h10,h11,h12,h13]=vars('minorC minorD minorLength pivot partialF minorF minorJ z0 z1 z2 z3 h10 h11 h12 h13')
const MH=(c,d,e,f,C,D,n,m,k,u,v0,x,y,z)=>[
 Good(c,d,n),Good(e,f,m),Good(C,D,k),F(c,d,n,u),F(e,f,m,v0),F(C,D,k,mul(u,v0)),
 J(a,A,c,d,n,x),J(a,A,e,f,m,y),J(a,A,C,D,k,z)]
const mg=m=>{const [c,d,e,f,C,D,n,k,u,v0,x,y,z]=vars('c d e f C D n k u v0 x y z');return every([c,d,e,f,C,D,n,k,u,v0,x,y,z],impl(...MH(c,d,e,f,C,D,n,m,k,u,v0,x,y,z),eq(z,mul(x,y))))}
const baseUnique=invoke([h0,h1,h2,h3,h4,h5,h6,h7],UHs(h0,h1,h2,h3,n,h4,h5,h6,h7),eq(h6,h7),[c,d,C,D,k,u,x,z],
 ['hyp','hyp','hyp',change(t=>F(C,D,k,t),mul(u,v0),u,rw(v0,1,'hyp','ring'),'hyp'),'hyp','hyp'],spec(mn,ug(mn),n,use('scope_signed_jacobi_unique',a,A)))
const mBase=gens([c,d,e,f,C,D,n,k,u,v0,x,y,z],intros(9,have(eq(v0,1),apply('array_product_zero',[e,f,v0]),
 rw(y,1,apply('scope_signed_jacobi_product_zero',[a,A,e,f,y]),via(x,sym(baseUnique),'ring')))))
const pDvd=witness(mul(u,v1),via(mul(u,mul(v1,p)),'ring',congr(t,mul(u,t),mul(v1,p),v0,sym())))
const hitThird=forward(dvd(p,mul(u,v0)),Hit(cells(C,D),k,p),
 invoke([mn,mv],[F(C,D,mn,mv)],iff(dvd(p,mv),Hit(cells(C,D),mn,p)),[k,mul(u,v0)],['hyp'],apply('array_product_prime_hits',[C,D,p])),pDvd)
const oldThirdF=invoke([h0,h1,h2,h3,h4,h5,h6,h7],[le(h4,kk),Cell(h0,h1,h4,h5),del(h0,h1,h2,h3,kk,h4),F(h0,h1,s(kk),h6),F(h2,h3,kk,h7)],eq(h6,mul(h5,h7)),
 [C,D,G,H,i,p,mul(u,v0),w1],[],spec(mn,delGoal(mn),kk,use('euler_array_product_delete')))
const oldThirdJ=invoke([h0,h1,h2,h3,h4,h5,h6,h7,h8],dh(h0,h1,h2,h3,kk,h4,h5,h6,h7,h8),eq(h7,mul(h6,h8)),
 [C,D,G,H,i,p,y1,z,w2],[],spec(mn,(()=>{const [c,d,e,f,t,p,v0,x,y]=vars('c d e f t p value x y');return every([c,d,e,f,t,p,v0,x,y],impl(...dh(c,d,e,f,mn,t,p,v0,x,y),eq(x,mul(v0,y))))})(),kk,use('scope_signed_jacobi_delete',a,A)))
const productCancel=mulCancel(mul(u,v1),w1,p,via(mul(u,mul(v1,p)),'ring',mul(u,v0),congr(t,mul(u,t),mul(v1,p),v0,sym()),mul(p,w1),'hyp','ring'),apply('nat_prime_ne_zero',[p]))
const mIH=invoke([h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12],MH(h0,h1,h2,h3,h4,h5,h6,m,h7,h8,h9,h10,h11,h12),eq(h12,mul(h10,h11)),
 [c,d,e,f,G,H,n,kk,u,v1,x,y0,w2],['hyp',apply('scope_signed_jacobi_good_prefix',[e,f,m]),apply('scope_prime_array_good_delete',[C,D,G,H,kk,i]),'hyp','hyp',
 change(t=>F(G,H,kk,t),w1,mul(u,v1),sym(),'hyp'),'hyp','hyp','hyp'])
const mFinal=rw(z,mul(y1,w2),'hyp',rw(y,mul(y0,y1),'hyp',rw(w2,mul(x,y0),mIH,'ring')))
const mEnd=obtain(w1,F(G,H,kk,w1),use('array_product_total',G,H,kk),obtain(w2,J(a,A,G,H,kk,w2),use('scope_signed_jacobi_product_total',a,A,G,H,kk),
 have(eq(mul(u,v0),mul(p,w1)),oldThirdF,have(eq(mul(u,v1),w1),productCancel,have(eq(z,mul(y1,w2)),oldThirdJ,mFinal)))))
const mMinor=obtainAll([G,H],del(C,D,G,H,kk,i),apply('euler_array_delete_exists',[C,D,i,kk]),mEnd)
const thirdSucc=obtain(kk,eq(k,s(kk)),posPred(k,leLt(0,i,k,zero(i))),
 have(le(i,kk),unsucc(i,kk,change(v=>lt(i,v),k,s(kk),'hyp','hyp')),
 have(Good(C,D,s(kk)),change(v=>Good(C,D,v),k,s(kk),'hyp','hyp'),
 have(F(C,D,s(kk),mul(u,v0)),change(v=>F(C,D,v,mul(u,v0)),k,s(kk),'hyp','hyp'),
 have(J(a,A,C,D,s(kk),z),change(v=>J(a,A,C,D,v,z),k,s(kk),'hyp','hyp'),mMinor)))))
const mHit=obtainAll([i,q],conj(lt(i,k),Cell(C,D,i,q),dvd(p,q)),hitThird,unpack([lt(i,k),Cell(C,D,i,q),dvd(p,q)],'hyp',
 have(Pr(q),goodAt(C,D,k,i,q),have(eq(q,p),forward(dvd(p,q),eq(q,p),apply('nat_prime_dvd_iff_eq',[q,p],['hyp',apply('nat_prime_ne_one',[p])])),
 have(Cell(C,D,i,p),change(v=>Cell(C,D,i,v),q,p,'hyp','hyp'),thirdSucc)))))
const mSignedLast=openRow(a,A,e,f,m,y1,r,have(S(p,a,A,y1),change(v=>S(v,a,A,y1),r,p,sameEntry(e,f,m,r,p),'hyp'),mHit))
const mStep=gens([c,d,e,f,C,D,n,k,u,v0,x,y,z],intros(9,peelProduct('array_product',[e,f],cells(e,f),m,v0,v1,p,
 have(Pr(p),goodAt(e,f,s(m),m,p,refl(s(m))),peelJ(a,A,e,f,m,y,y0,y1,mSignedLast)))))
lemma('scope_signed_jacobi_denominator_mul',[a,A],[],all(m,mg(m)),induct(m,mBase,mStep))
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const eulerRaw=JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8'))
const Euler=lift(eulerRaw),Beta=lift(eulerRaw[1]),rest=lift(eulerRaw[2])
const full=every([a,A],all(m,mg(m)))
lemma('scope_signed_jacobi_denominator_bundle',[],[Euler],and(Beta,full),both(left(rest),
 gens([a,A],apply('scope_signed_jacobi_denominator_mul',[a,A]))))
if(process.env.DEBUG_TRIAL){const {prover}=await import('../../tools/prover.mjs'); const req=request(process.argv[2]??'scope_signed_jacobi_denominator_bundle');console.log('proof bytes',JSON.stringify(req).length);const w=prover([]);try{const result=await w.trials([req[0],req[1],'?'],[req[2]]);console.log(JSON.stringify(result.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,2).map(y=>({reason:y.reason,path:y.path,claim:y.claim,goal:y.goal}))}))));}finally{await w.close()}}else await finish(process.argv[2]??'scope_signed_jacobi_denominator_bundle','.work/quadratic-reciprocity')
