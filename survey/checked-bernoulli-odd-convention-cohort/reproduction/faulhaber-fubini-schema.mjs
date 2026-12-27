import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl} from '../tools/order.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
// Instantiate the same rectangular fold proof for a fixed arithmetic relation
// T(i,j,z) with actual PA totality and functionality proofs. No generic predicate
// quantification appears in the generated first-order syntax.
export function fubiniSchema(key,params,T,total,unique){
 const [n,m,j,X,Y,Z,x,y,z,U,V,W,p,q,r]=vars('n m j X Y Z x y z U V W p q r')
 const rp=i=>(j,z)=>T(i,j,z),cp=j=>(i,z)=>T(i,j,z)
 const Row=(i,n,z)=>sum(rp(i),n,z),Col=(j,m,z)=>sum(cp(j),m,z)
 const rows=n=>(i,z)=>Row(i,n,z),cols=m=>(j,z)=>Col(j,m,z)
 const Rows=(m,n,z)=>sum(rows(n),m,z),Cols=(m,n,z)=>sum(cols(m),n,z)
 summation(key+'_row',[...params,m],rp(m),j=>total(m,j),(j,x,y)=>unique(m,j,x,y))
 summation(key+'_col',[...params,j],cp(j),i=>total(i,j),(i,x,y)=>unique(i,j,x,y))
 summation(key+'_rows',[...params,n],rows(n),i=>use(key+'_row_total',...params,i,n),(i,x,y)=>uniqueSum(key+'_row',[...params,i],rp(i),n,x,y))
 summation(key+'_cols',[...params,m],cols(m),j=>use(key+'_col_total',...params,j,m),(j,x,y)=>uniqueSum(key+'_col',[...params,j],cp(j),m,x,y))
 const peelCol=(m,j,X,x,z,body)=>peel(key+'_col',[...params,j],cp(j),m,X,x,z,body,'hyp')
 const ce=via(add(x,z),'hyp',rw(x,Y,uniqueSum(key+'_col',[...params,j],cp(j),m,x,Y),rw(z,Z,unique(m,j,z,Z),'ring')))
 lemma(key+'_colstep',[...params,m,j,X,Y,Z],[Col(j,s(m),X),Col(j,m,Y),T(m,j,Z)],eq(X,add(Y,Z)),peelCol(m,j,X,x,z,ce))
 const peelCols=(m,n,X,x,z,body)=>peel(key+'_cols',[...params,m],cols(m),n,X,x,z,body,'hyp')
 const peelRows=(n,m,X,x,z,body)=>peel(key+'_rows',[...params,n],rows(n),m,X,x,z,body,'hyp')
 const peelRow=(m,n,X,x,z,body)=>peel(key+'_row',[...params,m],rp(m),n,X,x,z,body,'hyp')
 const zeros=k=>{const t=v('zero');return all(t,imp(Cols(0,k,t),eq(t,0)))}
 const base=gen(X,intro(apply(key+'_cols_zero',[...params,0,X])))
 const zs=via(add(x,y),'hyp',rw(x,0,invoke([U],[Cols(0,n,U)],eq(U,0),[x]),rw(y,0,apply(key+'_col_zero',[...params,n,y]),'ring')))
 lemma(key+'_zeroheight',params,[],all(n,zeros(n)),induct(n,base,gen(X,intro(peelCols(0,n,X,x,y,zs)))))
 const extProp=n=>{const [X,Y,Z]=vars('ExtX ExtY ExtZ');return every([X,Y,Z],impl(Cols(s(m),n,X),Cols(m,n,Y),Row(m,n,Z),eq(X,add(Y,Z))))}
 const eb=gens([X,Y,Z],intros(3,via(0,apply(key+'_cols_zero',[...params,s(m),X]),rw(Y,0,apply(key+'_cols_zero',[...params,m,Y]),rw(Z,0,apply(key+'_row_zero',[...params,m,Z]),'ring')))))
 const eIH=invoke([U,V,W],[Cols(s(m),n,U),Cols(m,n,V),Row(m,n,W)],eq(U,add(V,W)),[x,y,z])
 const eLast=apply(key+'_colstep',[...params,m,n,p,q,r])
 const ee=via(add(x,p),'hyp',add(add(y,z),add(q,r)),rw(x,add(y,z),eIH,rw(p,add(q,r),eLast,'ring')),add(add(y,q),add(z,r)),'ring',rw(add(y,q),Y,sym(),rw(add(z,r),Z,sym(),'ring')))
 const es=gens([X,Y,Z],intros(3,peelCols(s(m),n,X,x,p,peelCols(m,n,Y,y,q,peelRow(m,n,Z,z,r,ee)))))
 lemma(key+'_extend',[...params,m],[],all(n,extProp(n)),induct(n,eb,es))
 const fub=m=>every([X,Y],impl(Rows(m,n,X),Cols(m,n,Y),eq(X,Y)))
 const fb=gens([X,Y],intros(2,via(0,apply(key+'_rows_zero',[...params,n,X]),sym(invoke([U],[Cols(0,n,U)],eq(U,0),[Y],['hyp'],spec(j,zeros(j),n,use(key+'_zeroheight',...params)))))))
 const fIH=invoke([U,V],[Rows(m,n,U),Cols(m,n,V)],eq(U,V),[x,z])
 const fExt=invoke([U,V,W],[Cols(s(m),n,U),Cols(m,n,V),Row(m,n,W)],eq(U,add(V,W)),[Y,z,y],['hyp','hyp','hyp'],spec(j,extProp(j),n,use(key+'_extend',...params,m)))
 const fe=via(add(x,y),'hyp',add(z,y),rw(x,z,fIH,'ring'),sym(fExt))
 const fs=gens([X,Y],intros(2,peelRows(n,m,X,x,y,obtain(z,Cols(m,n,z),use(key+'_cols_total',...params,m,n),fe))))
 lemma(key+'_fubini',[...params,n],[],all(m,fub(m)),induct(m,fb,fs))
 return {Row,Col,Rows,Cols,row:rp,col:cp,rows,cols}
}
