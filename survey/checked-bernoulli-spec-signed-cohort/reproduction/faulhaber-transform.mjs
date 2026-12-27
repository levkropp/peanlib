import {UTerm,USum,UniformConv} from './faulhaber-uniform.mjs'
import {AltTerm,AltSum} from './faulhaber-alternating.mjs'
import {KTerm,KSum} from './faulhaber-kernel.mjs'
import {fubiniSchema} from './faulhaber-fubini-schema.mjs'
import {linearSumLaw} from './faulhaber-fold-laws.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,posSucc} from '../tools/order.mjs'
import {choose as C,even as E} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose,outside} from '../tools/choose.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
const [A,B,Cc,D,r,i,j,k,l,z,t,u,w,x,y,c,d,h,a,b,X,Y,Z,U,V,W,P,Q,R,Ss,Fm]=vars('A B C D r i j k l z t u w x y c d h a b X Y Z U V W P Q R S Fm')
const altKey=S=>S===0?'faulhaber_even':'faulhaber_odd',kernelKey=S=>S===0?'faulhaber_kernel_even':'faulhaber_kernel_odd',key=S=>S===0?'faulhaber_transform_even':'faulhaber_transform_odd'
export const MTerm=(S,A,B,r,j,i,z)=>{const [w,x]=vars('kernel weight value');return exists([w,x],conj(KTerm(S,r,i,j,w),entry(A,B,i,x),eq(z,mul(w,x))))}
const fields=(S,A,B,r,j,i,z,w,x)=>[KTerm(S,r,i,j,w),entry(A,B,i,x),eq(z,mul(w,x))]
const openM=(S,A,B,r,j,i,z,w,x,body,pr='hyp')=>obtainAll([w,x],conj(...fields(S,A,B,r,j,i,z,w,x)),pr,unpack(fields(S,A,B,r,j,i,z,w,x),'hyp',body))
export const ATerm=(S,A,B,r,i,z)=>{const [c,x]=vars('masked choose value');return exists([c,x],conj(AltTerm(S,r,i,c),entry(A,B,i,x),eq(z,mul(c,x))))}
const afields=(S,A,B,r,i,z,h,x)=>[AltTerm(S,r,i,h),entry(A,B,i,x),eq(z,mul(h,x))]
const openA=(S,A,B,r,i,z,h,x,body,pr='hyp')=>obtainAll([h,x],conj(...afields(S,A,B,r,i,z,h,x)),pr,unpack(afields(S,A,B,r,i,z,h,x),'hyp',body))
const at=(S,A,B,r)=>(i,z)=>ATerm(S,A,B,r,i,z)
export const ASum=(S,A,B,r,l,z)=>sum(at(S,A,B,r),l,z)
const schemas=[]
for(const S of [0,1]){
 const nm=key(S),km=kernelKey(S),am=altKey(S)
 lemma(nm+'_cell_total',[A,B,r,j,i],[],ex(z,MTerm(S,A,B,r,j,i,z)),obtain(w,KTerm(S,r,i,j,w),apply(km+'_term_total',[r,i,j]),obtain(x,entry(A,B,i,x),readEntry(A,B,i),witnesses([mul(w,x),w,x],pack('hyp','hyp','ring')))))
 const uq=via(mul(w,x),'hyp',mul(u,y),rw(w,u,apply(km+'_term_unique',[r,i,j,w,u]),rw(x,y,sameEntry(A,B,i,x,y),'ring')),sym())
 lemma(nm+'_cell_unique',[A,B,r,j,i,z,t],[MTerm(S,A,B,r,j,i,z),MTerm(S,A,B,r,j,i,t)],eq(z,t),openM(S,A,B,r,j,i,z,w,x,openM(S,A,B,r,j,i,t,u,y,uq)))
 const M=(j,i,z)=>MTerm(S,A,B,r,j,i,z)
 const sch=fubiniSchema(nm,[A,B,r],M,(j,i)=>apply(nm+'_cell_total',[A,B,r,j,i]),(j,i,z,t)=>apply(nm+'_cell_unique',[A,B,r,j,i,z,t]));schemas.push(sch)
 lemma(nm+'_altterm_total',[A,B,r,i],[],ex(z,ATerm(S,A,B,r,i,z)),obtain(h,AltTerm(S,r,i,h),apply(am+'_term_total',[r,i]),obtain(x,entry(A,B,i,x),readEntry(A,B,i),witnesses([mul(h,x),h,x],pack('hyp','hyp','ring')))))
 const auq=via(mul(h,x),'hyp',mul(c,y),rw(h,c,apply(am+'_term_unique',[r,i,h,c]),rw(x,y,sameEntry(A,B,i,x,y),'ring')),sym())
 lemma(nm+'_altterm_unique',[A,B,r,i,z,t],[ATerm(S,A,B,r,i,z),ATerm(S,A,B,r,i,t)],eq(z,t),openA(S,A,B,r,i,z,h,x,openA(S,A,B,r,i,t,c,y,auq)))
 summation(nm+'_alt',[A,B,r],at(S,A,B,r),i=>apply(nm+'_altterm_total',[A,B,r,i]),(i,z,t)=>apply(nm+'_altterm_unique',[A,B,r,i,z,t]))
 // Each row is the ordinary full (not parity-masked) binomial sum at j, multiplied by the one parity gate at j.
 const KF=[AltTerm(S,r,j,a),C(j,i,b),eq(w,mul(a,b))],UF=[entry(A,B,i,y),C(j,i,d),eq(t,mul(y,d))]
 const rowE=via(mul(w,x),'hyp',mul(mul(a,b),x),rw(w,mul(a,b),'hyp','ring'),mul(mul(c,d),y),rw(a,c,apply(am+'_term_unique',[r,j,a,c]),rw(b,d,sameChoose(j,i,b,d),rw(x,y,sameEntry(A,B,i,x,y),'ring'))),mul(c,mul(y,d)),'ring',rw(mul(y,d),t,sym(),'ring'))
 lemma(nm+'_row_cell',[A,B,r,j,i,c,z,t],[AltTerm(S,r,j,c),MTerm(S,A,B,r,j,i,z),UTerm(A,B,j,i,t)],eq(z,mul(c,t)),
 openM(S,A,B,r,j,i,z,w,x,obtainAll([a,b],conj(...KF),'hyp',unpack(KF,'hyp',obtainAll([y,d],conj(...UF),'hyp',unpack(UF,'hyp',rowE))))))
 const mr={name:nm+'_row',params:[A,B,r,j],term:(i,z)=>MTerm(S,A,B,r,j,i,z)},ur={name:'faulhaber_uniform',params:[A,B,j],term:(i,z)=>UTerm(A,B,j,i,z)}
 linearSumLaw(nm+'_row_scale',[A,B,r,j,c],[mr,ur],x=>x[0],x=>mul(c,x[1]))
 const rp=L=>{const [i,z,t]=vars('index z t');return every([i,z,t],impl(lt(i,L),MTerm(S,A,B,r,j,i,z),UTerm(A,B,j,i,t),eq(z,mul(c,t))))}
 const rowPoint=gens([i,z,t],intros(3,apply(nm+'_row_cell',[A,B,r,j,i,c,z,t])))
 const [LL,XX,YY]=vars('length x y')
 const rowS=invoke([XX,YY],[sch.Row(j,l,XX),USum(A,B,j,l,YY)],eq(XX,mul(c,YY)),[X,Y],['hyp','hyp'],mp(rp(l),spec(LL,imp(rp(LL),every([XX,YY],impl(sch.Row(j,LL,XX),USum(A,B,j,LL,YY),eq(XX,mul(c,YY))))),l,use(nm+'_row_scale',A,B,r,j,c)),rowPoint))
 lemma(nm+'_row_value',[A,B,r,j,l,c,X,Y],[AltTerm(S,r,j,c),sch.Row(j,l,X),USum(A,B,j,l,Y)],eq(X,mul(c,Y)),rowS)
 // Each column is the truncated alternating coefficient kernel multiplied by its original entry.
 const colE=via(mul(w,x),'hyp',mul(t,c),rw(w,t,apply(km+'_term_unique',[r,i,j,w,t]),rw(x,c,sameEntry(A,B,i,x,c),'ring')),'ring')
 lemma(nm+'_col_cell',[A,B,r,i,j,c,z,t],[entry(A,B,i,c),MTerm(S,A,B,r,j,i,z),KTerm(S,r,i,j,t)],eq(z,mul(c,t)),openM(S,A,B,r,j,i,z,w,x,colE))
 const mc={name:nm+'_col',params:[A,B,r,i],term:(j,z)=>MTerm(S,A,B,r,j,i,z)},kc={name:km,params:[r,i],term:(j,z)=>KTerm(S,r,i,j,z)}
 linearSumLaw(nm+'_col_scale',[A,B,r,i,c],[mc,kc],x=>x[0],x=>mul(c,x[1]))
 const cp=L=>{const [j,z,t]=vars('j z t');return every([j,z,t],impl(lt(j,L),MTerm(S,A,B,r,j,i,z),KTerm(S,r,i,j,t),eq(z,mul(c,t))))}
 const colPoint=gens([j,z,t],intros(3,apply(nm+'_col_cell',[A,B,r,i,j,c,z,t])))
 const colS=invoke([XX,YY],[sch.Col(i,l,XX),KSum(S,r,i,l,YY)],eq(XX,mul(c,YY)),[X,Y],['hyp','hyp'],mp(cp(l),spec(LL,imp(cp(LL),every([XX,YY],impl(sch.Col(i,LL,XX),KSum(S,r,i,LL,YY),eq(XX,mul(c,YY))))),l,use(nm+'_col_scale',A,B,r,i,c)),colPoint))
 lemma(nm+'_col_value',[A,B,r,i,l,c,X,Y],[entry(A,B,i,c),sch.Col(i,l,X),KSum(S,r,i,l,Y)],eq(X,mul(c,Y)),colS)
}
export const MRow=(S,A,B,r,j,l,z)=>sum((i,x)=>MTerm(S,A,B,r,j,i,x),l,z)
export const MCol=(S,A,B,r,i,l,z)=>sum((j,x)=>MTerm(S,A,B,r,j,i,x),l,z)
export const MRows=(S,A,B,r,m,n,z)=>sum((j,x)=>MRow(S,A,B,r,j,n,x),m,z)
export const MCols=(S,A,B,r,m,n,z)=>sum((i,x)=>MCol(S,A,B,r,i,m,x),n,z)
// The row of the ordinary binomial transform is supported on indices i≤j.
const uf=(A,B,r,i,z,x,h)=>[entry(A,B,i,x),C(r,i,h),eq(z,mul(x,h))]
const openU=(A,B,r,i,z,x,h,body,pr='hyp')=>obtainAll([x,h],conj(...uf(A,B,r,i,z,x,h)),pr,unpack(uf(A,B,r,i,z,x,h),'hyp',body))
const ut=(A,B,r)=>(i,z)=>UTerm(A,B,r,i,z)
lemma('faulhaber_uniform_outside',[A,B,r,i,z],[lt(r,i),UTerm(A,B,r,i,z)],eq(z,0),openU(A,B,r,i,z,x,h,via(mul(x,h),'hyp',rw(h,0,outside(r,i,h),'ring'))))
lemma('faulhaber_uniform_diag',[A,B,r,z,x],[entry(A,B,r,x),UTerm(A,B,r,r,z)],eq(z,x),openU(A,B,r,r,z,y,h,via(mul(y,h),'hyp',rw(y,x,sameEntry(A,B,r,y,x),rw(h,1,apply('nat_choose_self',[r,h]),'ring')))))
const tailProp=k=>{const [X,Y]=vars('full prefix');return every([X,Y],impl(USum(A,B,j,add(s(j),k),X),USum(A,B,j,s(j),Y),eq(X,Y)))}
const tailBase=gens([X,Y],intros(2,uniqueSum('faulhaber_uniform',[A,B,j],ut(A,B,j),s(j),X,Y,change(t=>USum(A,B,j,t,X),add(s(j),0),s(j),'ring','hyp'),'hyp')))
const tailIH=invoke([U,V],[USum(A,B,j,add(s(j),k),U),USum(A,B,j,s(j),V)],eq(U,V),[x,Y])
const outsideProof=ltLe(j,s(j),add(s(j),k),refl(s(j)),witness(k,'ring'))
const tailStep=gens([X,Y],intros(2,peel('faulhaber_uniform',[A,B,j],ut(A,B,j),add(s(j),k),X,x,y,via(add(x,y),'hyp',rw(x,Y,tailIH,rw(y,0,apply('faulhaber_uniform_outside',[A,B,j,add(s(j),k),y],[outsideProof,'hyp']),'ring'))),change(t=>USum(A,B,j,t,X),add(s(j),s(k)),s(add(s(j),k)),'ring','hyp'))))
lemma('faulhaber_uniform_tail',[A,B,j],[],all(k,tailProp(k)),induct(k,tailBase,tailStep))
const tailUse=invoke([U,V],[USum(A,B,j,add(s(j),k),U),USum(A,B,j,s(j),V)],eq(U,V),[X,W],[change(t=>USum(A,B,j,t,X),r,add(s(j),k),sym(),'hyp'),'hyp'],spec(l,tailProp(l),k,use('faulhaber_uniform_tail',A,B,j)))
const diagP=peel('faulhaber_uniform',[A,B,j],ut(A,B,j),j,W,u,w,via(W,tailUse,add(u,w),'hyp',rw(u,Y,uniqueSum('faulhaber_uniform',[A,B,j],ut(A,B,j),j,u,Y),rw(w,c,apply('faulhaber_uniform_diag',[A,B,j,w,c]),'ring'))))
lemma('faulhaber_uniform_row_tail',[A,B,j,r,c,X,Y],[lt(j,r),entry(A,B,j,c),USum(A,B,j,r,X),USum(A,B,j,j,Y)],eq(X,add(Y,c)),gap(k,s(j),r,obtain(W,USum(A,B,j,s(j),W),use('faulhaber_uniform_total',A,B,j,s(j)),diagP)))
for(const S of [0,1]){
 const nm=key(S),km=kernelKey(S),am=altKey(S),other=1-S
 // Every row uses the complete ordinary Bernoulli transform at j and parity gate c.
 const altEq=(A,B,z,p)=>openA(S,A,B,r,j,z,h,x,via(mul(h,x),'hyp',rw(h,c,apply(am+'_term_unique',[r,j,h,c]),rw(x,p,sameEntry(A,B,j,x,p),'ring'))))
 const correctionEq=openTlocal()
 function openTlocal(){const [h,u]=vars('alt weight choose one');const ff=[AltTerm(S,r,j,h),C(j,1,u),eq(w,mul(h,u))];return obtainAll([h,u],conj(...ff),'hyp',unpack(ff,'hyp',via(mul(h,u),'hyp',rw(h,c,apply(am+'_term_unique',[r,j,h,c]),rw(u,j,apply('nat_choose_one_right',[j,u]),'ring')))))}
 const [qA,qB]=vars('entry p entry q')
 const pEq=altEq(A,B,z,qA),qEq=altEq(Cc,D,t,qB)
 const rA=apply(nm+'_row_value',[A,B,r,j,r,c,X,U]),rB=apply(nm+'_row_value',[Cc,D,r,j,r,c,Y,V])
 const tA=apply('faulhaber_uniform_row_tail',[A,B,j,r,qA,U,P]),tB=apply('faulhaber_uniform_row_tail',[Cc,D,j,r,qB,V,Q])
 const cv=invoke([i,x,y],[le(i,r),USum(A,B,i,i,x),USum(Cc,D,i,i,y)],eq(x,add(y,mul(i,Fm))),[j,P,Q],[weaken(j,r,'hyp'),'hyp','hyp'])
 const rowBal=via(add(mul(c,U),mul(c,qB)),rw(X,mul(c,U),rA,rw(t,mul(c,qB),qEq,'ring')),add(mul(c,add(P,qA)),mul(c,qB)),rw(U,add(P,qA),tA,'ring'),add(mul(c,add(add(Q,mul(j,Fm)),qA)),mul(c,qB)),rw(P,add(Q,mul(j,Fm)),cv,'ring'),add(add(mul(c,add(Q,qB)),mul(c,qA)),mul(Fm,mul(c,j))),'ring',add(add(mul(c,V),mul(c,qA)),mul(Fm,mul(c,j))),rw(add(Q,qB),V,sym(tB),'ring'),rw(mul(c,V),Y,sym(rB),rw(mul(c,qA),z,sym(pEq),rw(mul(c,j),w,sym(correctionEq),'ring'))))
 const rowResult=eq(add(X,t),add(add(Y,z),mul(Fm,w)))
 lemma(nm+'_row_balance',[A,B,Cc,D,r,j,Fm,X,Y,z,t,w],[lt(j,r),UniformConv(A,B,Cc,D,r,Fm),MRow(S,A,B,r,j,r,X),MRow(S,Cc,D,r,j,r,Y),ATerm(S,A,B,r,j,z),ATerm(S,Cc,D,r,j,t),KTerm(S,r,1,j,w)],rowResult,
 obtain(c,AltTerm(S,r,j,c),apply(am+'_term_total',[r,j]),obtain(qA,entry(A,B,j,qA),readEntry(A,B,j),obtain(qB,entry(Cc,D,j,qB),readEntry(Cc,D,j),obtain(P,USum(A,B,j,j,P),use('faulhaber_uniform_total',A,B,j,j),obtain(Q,USum(Cc,D,j,j,Q),use('faulhaber_uniform_total',Cc,D,j,j),obtain(U,USum(A,B,j,r,U),use('faulhaber_uniform_total',A,B,j,r),obtain(V,USum(Cc,D,j,r,V),use('faulhaber_uniform_total',Cc,D,j,r),rowBal))))))))
 const rowGraphs=[{name:nm+'_rows',params:[A,B,r,r],term:(j,z)=>MRow(S,A,B,r,j,r,z)},{name:nm+'_rows',params:[Cc,D,r,r],term:(j,z)=>MRow(S,Cc,D,r,j,r,z)},{name:nm+'_alt',params:[A,B,r],term:at(S,A,B,r)},{name:nm+'_alt',params:[Cc,D,r],term:at(S,Cc,D,r)},{name:km,params:[r,1],term:(j,z)=>KTerm(S,r,1,j,z)}]
 linearSumLaw(nm+'_rows_balance_fold',[A,B,Cc,D,r,Fm],rowGraphs,z=>add(z[0],z[3]),z=>add(add(z[1],z[2]),mul(Fm,z[4])))
 const rr=L=>{const [j,X,Y,z,t,w]=vars('j X Y z t w');return every([j,X,Y,z,t,w],impl(lt(j,L),MRow(S,A,B,r,j,r,X),MRow(S,Cc,D,r,j,r,Y),ATerm(S,A,B,r,j,z),ATerm(S,Cc,D,r,j,t),KTerm(S,r,1,j,w),eq(add(X,t),add(add(Y,z),mul(Fm,w)))))}
 const points=vars('j x y z t w');const pt=gens(points,intros(6,apply(nm+'_row_balance',[A,B,Cc,D,r,points[0],Fm,...points.slice(1)])))
 const [L0,X0,Y0,Z0,T0,W0]=vars('length X0 Y0 Z0 T0 W0')
 const hs=(L,v)=>[MRows(S,A,B,r,L,r,v[0]),MRows(S,Cc,D,r,L,r,v[1]),ASum(S,A,B,r,L,v[2]),ASum(S,Cc,D,r,L,v[3]),KSum(S,r,1,L,v[4])]
 const result=v=>eq(add(v[0],v[3]),add(add(v[1],v[2]),mul(Fm,v[4])))
 const all=[X0,Y0,Z0,T0,W0]
 const rb=invoke(all,hs(r,all),result(all),[X,Y,z,t,w],['hyp','hyp','hyp','hyp','hyp'],mp(rr(r),spec(L0,imp(rr(L0),every(all,impl(...hs(L0,all),result(all)))),r,use(nm+'_rows_balance_fold',A,B,Cc,D,r,Fm)),pt))
 lemma(nm+'_rows_balance',[A,B,Cc,D,r,Fm,X,Y,z,t,w],[UniformConv(A,B,Cc,D,r,Fm),...hs(r,[X,Y,z,t,w])],rowResult,rb)
}
for(const ei of [true,false]){
 const tag=ei?'even':'odd',par=ei?E(r):neg(E(r)),parVal=ei?eq(add(X,z),Y):eq(X,add(Y,z))
 const cv0=apply('faulhaber_transform_even_col_value',[A,B,r,i,r,x,X,U]),cv1=apply('faulhaber_transform_odd_col_value',[A,B,r,i,r,x,Y,V])
 const kern=apply('faulhaber_kernel_truncated_'+tag,[r,i,h,U,V])
 const evenProof=via(add(mul(x,U),mul(x,h)),rw(X,mul(x,U),cv0,rw(z,mul(x,h),'hyp','ring')),mul(x,add(U,h)),'ring',mul(x,V),rw(add(U,h),V,kern,'ring'),sym(cv1))
 const oddProof=via(mul(x,U),cv0,mul(x,add(V,h)),rw(U,add(V,h),kern,'ring'),add(mul(x,V),mul(x,h)),'ring',rw(mul(x,V),Y,sym(cv1),rw(mul(x,h),z,sym(),'ring')))
 lemma('faulhaber_transform_col_balance_'+tag,[A,B,r,i,X,Y,z],[lt(i,r),par,MCol(0,A,B,r,i,r,X),MCol(1,A,B,r,i,r,Y),UTerm(A,B,r,i,z)],parVal,
 openU(A,B,r,i,z,x,h,obtain(U,KSum(0,r,i,r,U),use('faulhaber_kernel_even_total',r,i,r),obtain(V,KSum(1,r,i,r,V),use('faulhaber_kernel_odd_total',r,i,r),ei?evenProof:oddProof))))
 const cg=[{name:'faulhaber_transform_even_cols',params:[A,B,r,r],term:(i,z)=>MCol(0,A,B,r,i,r,z)},{name:'faulhaber_transform_odd_cols',params:[A,B,r,r],term:(i,z)=>MCol(1,A,B,r,i,r,z)},{name:'faulhaber_uniform',params:[A,B,r],term:ut(A,B,r)}]
 const lhs=z=>ei?add(z[0],z[2]):z[0],rhs=z=>ei?z[1]:add(z[1],z[2])
 linearSumLaw('faulhaber_transform_cols_fold_'+tag,[A,B,r],cg,lhs,rhs)
 const pp=L=>{const [i,X,Y,z]=vars('idx a b z');return every([i,X,Y,z],impl(lt(i,L),MCol(0,A,B,r,i,r,X),MCol(1,A,B,r,i,r,Y),UTerm(A,B,r,i,z),eq(lhs([X,Y,z]),rhs([X,Y,z]))))}
 const pvars=vars('i X Y z'),pterm=gens(pvars,intros(4,apply('faulhaber_transform_col_balance_'+tag,[A,B,r,...pvars])))
 const [LL,XX,YY,ZZ]=vars('length X Y Z'),v=[XX,YY,ZZ]
 const ps=(L,v)=>[MCols(0,A,B,r,r,L,v[0]),MCols(1,A,B,r,r,L,v[1]),USum(A,B,r,L,v[2])]
 const sol=invoke(v,ps(r,v),eq(lhs(v),rhs(v)),[X,Y,z],['hyp','hyp','hyp'],mp(pp(r),spec(LL,imp(pp(LL),every(v,impl(...ps(LL,v),eq(lhs(v),rhs(v))))),r,use('faulhaber_transform_cols_fold_'+tag,A,B,r)),pterm))
 lemma('faulhaber_transform_cols_balance_'+tag,[A,B,r,X,Y,z],[par,...ps(r,[X,Y,z])],parVal,sol)
}
