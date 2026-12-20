// Equality of nested sums for arbitrary beta-coded rectangular matrices.
// Splitting the last row out of a column-first sum constructs fresh
// witnesses for both sums. No assumption that the two codes coincide.
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {entry} from './sequence.mjs'
import {pair} from './matrix.mjs'
import {rowCell,colCell,rowSum,colSum,byRows,byCols,uniqueSum,peel} from './sums.mjs'

const [a,b,m,n,x,y,z,u,w,r,t,g,h,i,j,l,V,W]=vars('matrix stride height width x y z u w r t g h i j l V W')
const rows=n=>(i,x)=>rowSum(a,b,i,n,x)
const cols=m=>(j,x)=>colSum(a,b,j,m,x)
const R=(m,n,x)=>byRows(a,b,m,n,x)
const C=(m,n,x)=>byCols(a,b,m,n,x)
const last=(m,n,x)=>rowSum(a,b,m,n,x)
const parts=(n,z,x,y)=>[C(m,n,x),last(m,n,y),eq(z,add(x,y))]
const split=(n,z)=>{const [p,q]=vars('earlier last');return exists([p,q],conj(...parts(n,z,p,q)))}
const split0=gen(z,intro(witnesses([0,0],pack(use('la_columns_empty',a,b,m),
  use('la_row_empty',a,b,m),via(0,apply('la_columns_zero',[a,b,s(m),z]),sym(['add0',0]))))))
// z=u+w, w=r+t where r is the shortened final column and t the corner.
// u=x+y splits all earlier columns into their prefix and final row.
const assemble=witnesses([add(x,r),add(y,t)],pack(
  apply('la_columns_snoc',[a,b,m,n,x,r]),apply('la_row_snoc',[a,b,m,n,y,t]),
  via(add(u,w),'hyp',rw(u,add(x,y),'hyp',rw(w,add(r,t),'hyp')))))
const splitStep=gen(z,intro(peel('la_columns',[a,b,s(m)],cols(s(m)),n,z,u,w,
  peel('la_column',[a,b,n],colCell(a,b,n),m,w,r,t,
    obtainAll([x,y],conj(...parts(n,u,x,y)),invoke([g],[C(s(m),n,g)],split(n,g),[u]),
      unpack(parts(n,u,x,y),'hyp',assemble))))))
lemma('la_split',[a,b,m],[],all(n,all(z,imp(C(s(m),n,z),split(n,z)))),
  induct(n,split0,splitStep))

// A zero-height rectangle contributes zero at every column.
const zeroStep=gen(z,intro(peel('la_columns',[a,b,0],cols(0),n,z,u,w,
  via(add(u,w),'hyp',rw(w,0,apply('la_column_zero',[a,b,n,w]),
    via(u,['add0',u],invoke([g],[C(0,n,g)],eq(g,0),[u])))))))
lemma('la_zero_height',[a,b],[],all(n,all(z,imp(C(0,n,z),eq(z,0)))),
  induct(n,gen(z,intro(apply('la_columns_zero',[a,b,0,z]))),zeroStep))

const law=m=>every([x,y],impl(R(m,n,x),C(m,n,y),eq(x,y)))
const empty=gens([x,y],intros(2,via(0,apply('la_rows_zero',[a,b,n,x]),
  sym(mp(C(0,n,y),use('la_zero_height',a,b,n,y))))))
const previous=invoke([g,h],[R(m,n,g),C(m,n,h)],eq(g,h),[u,r])
const finalRow=uniqueSum('la_row',[a,b,m],rowCell(a,b,m),n,w,t)
const combine=via(add(u,w),'hyp',add(r,t),rw(u,r,previous,rw(w,t,finalRow,'rfl')),sym())
const advance=gens([x,y],intros(2,peel('la_rows',[a,b,n],rows(n),m,x,u,w,
  obtainAll([r,t],conj(...parts(n,y,r,t)),mp(C(s(m),n,y),use('la_split',a,b,m,n,y)),
    unpack(parts(n,y,r,t),'hyp',combine)))))
lemma('matrix_sum_transpose',[a,b,n],[],all(m,law(m)),induct(m,empty,advance))
