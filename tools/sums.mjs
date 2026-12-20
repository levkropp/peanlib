// Reusable finite-sum proof scheme. Each instantiation produces closed
// first-order formulas, beta witnesses and ordinary induction certificates.
// A term at index i may itself be a sum with its own witnesses.
import {vars,add,mul,and,both,witness,witnesses,use} from './calculus.mjs'
import {posSucc} from './order.mjs'
import {entry,sequence} from './sequence.mjs'
import {sameEntry,readEntry} from './entry.mjs'

import {pair} from './matrix.mjs'

export const rowCell=(a,b,i)=>(j,w)=>entry(a,b,pair(i,j),w)
export const colCell=(a,b,j)=>(i,w)=>entry(a,b,pair(i,j),w)
import {foldScheme} from './fold.mjs'
export const {fold:sum,declare:summation,peel,peelParts,uniqueValue:uniqueSum} =
  foldScheme(add,0,0,0,both(posSucc(mul(1,0)),witness(0,'ring')))
export const rowSum=(a,b,i,n,x)=>sum(rowCell(a,b,i),n,x)
export const colSum=(a,b,j,m,x)=>sum(colCell(a,b,j),m,x)
export const byRows=(a,b,m,n,x)=>sum((i,u)=>rowSum(a,b,i,n,u),m,x)
export const byCols=(a,b,m,n,x)=>sum((j,u)=>colSum(a,b,j,m,u),n,x)

const [a,b,r,n]=vars('matrix stride fixed length')
summation('la_row',[a,b,r],rowCell(a,b,r),i=>readEntry(a,b,pair(r,i)),
  (i,x,y)=>sameEntry(a,b,pair(r,i),x,y))
summation('la_column',[a,b,r],colCell(a,b,r),i=>readEntry(a,b,pair(i,r)),
  (i,x,y)=>sameEntry(a,b,pair(i,r),x,y))
summation('la_rows',[a,b,n],(i,x)=>rowSum(a,b,i,n,x),i=>use('la_row_total',a,b,i,n),
  (i,x,y)=>uniqueSum('la_row',[a,b,i],rowCell(a,b,i),n,x,y))
summation('la_columns',[a,b,n],(i,x)=>colSum(a,b,i,n,x),i=>use('la_column_total',a,b,i,n),
  (i,x,y)=>uniqueSum('la_column',[a,b,i],colCell(a,b,i),n,x,y))
