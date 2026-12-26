import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {entry} from '../tools/sequence.mjs'
import {pair} from '../tools/matrix.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {sum,summation,peel,uniqueSum,rowCell,colCell,rowSum,colSum,byRows,byCols} from '../tools/sums.mjs'
const [a,b,n,m,j,X,Y,Z,x,y,z,U,V,W,p,q,r]=vars('a b n m j X Y Z x y z U V W p q r')
const col=(m,j,X)=>colSum(a,b,j,m,X),row=(m,n,X)=>rowSum(a,b,m,n,X),cols=(m,n,X)=>byCols(a,b,m,n,X),rows=(m,n,X)=>byRows(a,b,m,n,X)
const cp=m=>i=>(x)=>col(m,i,x)
const colPeek=(m,j,X,x,z,body)=>peel('la_column',[a,b,j],colCell(a,b,j),m,X,x,z,body,'hyp')
const cpeq=via(add(x,z),'hyp',rw(x,Y,uniqueSum('la_column',[a,b,j],colCell(a,b,j),m,x,Y),rw(z,Z,sameEntry(a,b,pair(m,j),z,Z),'ring')))
lemma('faulhaber_col_step',[a,b,m,j,X,Y,Z],[col(s(m),j,X),col(m,j,Y),entry(a,b,pair(m,j),Z)],eq(X,add(Y,Z)),colPeek(m,j,X,x,z,cpeq))
const colP=(m)=>(i,z)=>col(m,i,z),rowP=(n)=>(i,z)=>row(i,n,z)
const peelCols=(m,n,X,x,z,body)=>peel('la_columns',[a,b,m],colP(m),n,X,x,z,body,'hyp')
const peelRows=(n,m,X,x,z,body)=>peel('la_rows',[a,b,n],rowP(n),m,X,x,z,body,'hyp')
const peelRow=(m,n,X,x,z,body)=>peel('la_row',[a,b,m],rowCell(a,b,m),n,X,x,z,body,'hyp')
const zeros=k=>{const t=v('zeroResult');return all(t,imp(cols(0,k,t),eq(t,0)))}
const base=gen(X,intro(apply('la_columns_zero',[a,b,0,X])))
const zs=via(add(x,y),'hyp',rw(x,0,invoke([U],[cols(0,n,U)],eq(U,0),[x]),rw(y,0,apply('la_column_zero',[a,b,n,y]),'ring')))
lemma('faulhaber_columns_empty_height',[a,b],[],all(n,zeros(n)),induct(n,base,gen(X,intro(peelCols(0,n,X,x,y,zs)))))
const extProp=n=>{const [X,Y,Z]=vars('extX extY extZ');return every([X,Y,Z],impl(cols(s(m),n,X),cols(m,n,Y),row(m,n,Z),eq(X,add(Y,Z))))}
const extBase=gens([X,Y,Z],intros(3,via(0,apply('la_columns_zero',[a,b,s(m),X]),rw(Y,0,apply('la_columns_zero',[a,b,m,Y]),rw(Z,0,apply('la_row_zero',[a,b,m,Z]),'ring')))))
const extIH=invoke([U,V,W],[cols(s(m),n,U),cols(m,n,V),row(m,n,W)],eq(U,add(V,W)),[x,y,z])
const extLast=apply('faulhaber_col_step',[a,b,m,n,p,q,r])
const extEq=via(add(x,p),'hyp',add(add(y,z),add(q,r)),rw(x,add(y,z),extIH,rw(p,add(q,r),extLast,'ring')),add(add(y,q),add(z,r)),'ring',rw(add(y,q),Y,sym(),rw(add(z,r),Z,sym(),'ring')))
const extStep=gens([X,Y,Z],intros(3,peelCols(s(m),n,X,x,p,peelCols(m,n,Y,y,q,peelRow(m,n,Z,z,r,extEq)))))
lemma('faulhaber_col_extend',[a,b,m],[],all(n,extProp(n)),induct(n,extBase,extStep))
const fub=m=>every([X,Y],impl(rows(m,n,X),cols(m,n,Y),eq(X,Y)))
const fb=gens([X,Y],intros(2,via(0,apply('la_rows_zero',[a,b,n,X]),sym(invoke([U],[cols(0,n,U)],eq(U,0),[Y],['hyp'],spec(j,zeros(j),n,use('faulhaber_columns_empty_height',a,b)))))))
const fIH=invoke([U,V],[rows(m,n,U),cols(m,n,V)],eq(U,V),[x,z])
const fExt=invoke([U,V,W],[cols(s(m),n,U),cols(m,n,V),row(m,n,W)],eq(U,add(V,W)),[Y,z,y],['hyp','hyp','hyp'],spec(j,extProp(j),n,use('faulhaber_col_extend',a,b,m)))
const fe=via(add(x,y),'hyp',add(z,y),rw(x,z,fIH,'ring'),sym(fExt))
const fs=gens([X,Y],intros(2,peelRows(n,m,X,x,y,obtain(z,cols(m,n,z),use('la_columns_total',a,b,m,n),fe))))
lemma('faulhaber_matrix_fubini',[a,b,n],[],all(m,fub(m)),induct(m,fb,fs))
