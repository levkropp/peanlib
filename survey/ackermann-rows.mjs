import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,posSucc,posPred} from '../tools/order.mjs'
import {entry} from '../tools/sequence.mjs'
import {appendCode,prefix,copyEntry} from '../tools/append.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {suffix,copySuffix,concatCode} from './ackermann-concat.mjs'
export const slots=i=>mul(3,i)
export const slot=(i,k)=>k===0?slots(i):add(slots(i),k)
export const rowParts=(a,b,i,m,n,z)=>[entry(a,b,slot(i,0),m),entry(a,b,slot(i,1),n),entry(a,b,slot(i,2),z)]
export const row=(a,b,i,m,n,z)=>conj(...rowParts(a,b,i,m,n,z))
export const rowBound=(i,N,k,p='hyp')=>trans(s(slot(i,k)),slots(s(i)),slots(N),witness(2-k,'ring'),times(3,3,s(i),N,refl(3),p))
const [a,b,i,N,M,m,n,z,h,t,c,d,e,f,l,x,j]=vars('a b i N M m n z h t c d e f l x j')
const cs=(A,B,C,D,len)=>[prefix(A,B,C,D,len)]
const pp=(A,B,C,D,i,N,k,x)=>copyEntry(A,B,C,D,slots(N),slot(i,k),x,rowBound(i,N,k))
const bb=(A,B,C,D,i,N,k,x)=>readBack(A,B,C,D,slots(N),slot(i,k),x,undefined,rowBound(i,N,k))
lemma('ack_row_copy',[a,b,c,d,N,i,m,n,z],[prefix(a,b,c,d,slots(N)),lt(i,N),row(a,b,i,m,n,z)],row(c,d,i,m,n,z),
 unpack(rowParts(a,b,i,m,n,z),'hyp',pack(pp(a,b,c,d,i,N,0,m),pp(a,b,c,d,i,N,1,n),pp(a,b,c,d,i,N,2,z))))
lemma('ack_row_back',[a,b,c,d,N,i,m,n,z],[prefix(a,b,c,d,slots(N)),lt(i,N),row(c,d,i,m,n,z)],row(a,b,i,m,n,z),
 unpack(rowParts(c,d,i,m,n,z),'hyp',pack(bb(a,b,c,d,i,N,0,m),bb(a,b,c,d,i,N,1,n),bb(a,b,c,d,i,N,2,z))))
export const copyRow=(a,b,c,d,N,i,m,n,z,p,q,r)=>apply('ack_row_copy',[a,b,c,d,N,i,m,n,z],[p,q,r])
export const backRow=(a,b,c,d,N,i,m,n,z,p,q,r)=>apply('ack_row_back',[a,b,c,d,N,i,m,n,z],[p,q,r])
const compPrefix=gens([i,x],intros(2,copyEntry(e,f,h,t,slot(N,2),i,x,ltLe(i,slots(N),slot(N,2),'hyp',witness(2,'rfl')),copyEntry(c,d,e,f,slot(N,1),i,x,ltLe(i,slots(N),slot(N,1),'hyp',witness(1,'rfl')),copyEntry(a,b,c,d,slots(N),i,x)))))
const end0=copyEntry(e,f,h,t,slot(N,2),slot(N,0),m,witness(1,'ring'),copyEntry(c,d,e,f,slot(N,1),slot(N,0),m,fromEq(s(slot(N,0)),slot(N,1))))
const end1=copyEntry(e,f,h,t,slot(N,2),slot(N,1),n,fromEq(s(slot(N,1)),slot(N,2)))
lemma('ack_append_row',[a,b,N,m,n,z],[],exists([h,t],and(prefix(a,b,h,t,slots(N)),row(h,t,N,m,n,z))),
 appendCode(a,b,slot(N,0),m,c,d,appendCode(c,d,slot(N,1),n,e,f,appendCode(e,f,slot(N,2),z,h,t,witnesses([h,t],both(compPrefix,pack(end0,end1,'hyp')))))))
export const appendRow=(a,b,N,m,n,z,h,t,body)=>obtainAll([h,t],and(prefix(a,b,h,t,slots(N)),row(h,t,N,m,n,z)),use('ack_append_row',a,b,N,m,n,z),unpack([prefix(a,b,h,t,slots(N)),row(h,t,N,m,n,z)],'hyp',body))
const sv=(k,x)=>change(j=>entry(c,d,j,x),add(slots(N),slot(i,k)),slot(add(N,i),k),'ring',copySuffix(a,b,c,d,slots(N),slots(M),slot(i,k),x,rowBound(i,M,k)))
lemma('ack_row_suffix',[a,b,c,d,N,M,i,m,n,z],[suffix(a,b,c,d,slots(N),slots(M)),lt(i,M),row(a,b,i,m,n,z)],row(c,d,add(N,i),m,n,z),
 unpack(rowParts(a,b,i,m,n,z),'hyp',pack(sv(0,m),sv(1,n),sv(2,z))))
export const suffixRow=(a,b,c,d,N,M,i,m,n,z,p,q,r)=>apply('ack_row_suffix',[a,b,c,d,N,M,i,m,n,z],[p,q,r])
const sb=(k,x)=>{const old=entry(a,b,slot(i,k),x),newCell=entry(c,d,slot(add(N,i),k),x);const [y]=vars('y');return obtain(y,entry(a,b,slot(i,k),y),readEntry(a,b,slot(i,k)),
 change(w=>entry(a,b,slot(i,k),w),y,x,sameEntry(c,d,slot(add(N,i),k),y,x,change(j=>entry(c,d,j,y),add(slots(N),slot(i,k)),slot(add(N,i),k),'ring',copySuffix(a,b,c,d,slots(N),slots(M),slot(i,k),y,rowBound(i,M,k))),'hyp'),'hyp'))}
lemma('ack_row_suffix_back',[a,b,c,d,N,M,i,m,n,z],[suffix(a,b,c,d,slots(N),slots(M)),lt(i,M),row(c,d,add(N,i),m,n,z)],row(a,b,i,m,n,z),unpack(rowParts(c,d,add(N,i),m,n,z),'hyp',pack(sb(0,m),sb(1,n),sb(2,z))))
export const suffixBack=(a,b,c,d,N,M,i,m,n,z,p,q,r)=>apply('ack_row_suffix_back',[a,b,c,d,N,M,i,m,n,z],[p,q,r])
// One finite block of three cells has unique fields.
lemma('ack_row_unique',[a,b,i,m,n,z,N,M,x],[row(a,b,i,m,n,z),row(a,b,i,N,M,x)],conj(eq(m,N),eq(n,M),eq(z,x)),
 unpack(rowParts(a,b,i,m,n,z),'hyp',unpack(rowParts(a,b,i,N,M,x),'hyp',pack(sameEntry(a,b,slot(i,0),m,N),sameEntry(a,b,slot(i,1),n,M),sameEntry(a,b,slot(i,2),z,x)))))
export const rowUnique=(a,b,i,m,n,z,M,N,x,p,q)=>apply('ack_row_unique',[a,b,i,m,n,z,M,N,x],[p,q])
