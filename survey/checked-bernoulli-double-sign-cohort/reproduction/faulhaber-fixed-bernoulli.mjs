import './faulhaber-double-sign.mjs'
import {UTerm,USum,Uniform,UniformConv} from './faulhaber-uniform.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,posSucc} from '../tools/order.mjs'
import {choose as C,even as E} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {sameChoose} from '../tools/choose.mjs'
import {peel} from '../tools/sums.mjs'
import {addCan} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
const [A,B,Cc,D,F,m,r,i,z,p,q,x,h,X,Y,k]=vars('A B C D F m r i z p q x h X Y k')
const bin=(r,i)=>i===0||i===r?1:bin(r-1,i-1)+bin(r-1,i)
const choose=(r,i)=>{
 if(i===0)return use('choose_first',r)
 if(i===r)return use('choose_last',r)
 const x=bin(r-1,i-1),y=bin(r-1,i)
 return change(t=>C(r,i,t),add(x,y),x+y,'ring',apply('choose_pascal',[r-1,i-1,x,y],[choose(r-1,i-1),choose(r-1,i)]))
}
const fields=[entry(A,B,i,x),C(r,i,h),eq(z,mul(x,h))]
lemma('faulhaber_fixed_term_value',[A,B,r,i,z,p,q],[UTerm(A,B,r,i,z),entry(A,B,i,p),C(r,i,q)],eq(z,mul(q,p)),obtainAll([x,h],conj(...fields),'hyp',unpack(fields,'hyp',via(mul(x,h),'hyp',rw(x,p,sameEntry(A,B,i,x,p),rw(h,q,sameChoose(r,i,h,q),'ring'))))))
const ps=vars('p0 p1 p2 p3 p4'),qs=vars('q0 q1 q2 q3 q4')
const sumTerms=xs=>xs.reduce((s,t)=>add(s,t),0)
const weighted=(r,ps)=>sumTerms(ps.slice(0,r).map((p,j)=>mul(bin(r,j),p)))
const prefixName=(r,n)=>n===r?'faulhaber_fixed_row_'+r:'faulhaber_fixed_row_'+r+'_prefix_'+n
function fixedFold(A,B,r,ps,n,z){
 if(n===0)return apply('faulhaber_uniform_zero',[A,B,r,z])
 const [u,w]=vars('prefixValue lastValue')
 const p=ps[n-1],c=bin(r,n-1),t=(i,z)=>UTerm(A,B,r,i,z)
 const prev=n===1?apply('faulhaber_uniform_zero',[A,B,r,u]):apply(prefixName(r,n-1),[A,B,...ps.slice(0,n-1),u])
 return peel('faulhaber_uniform',[A,B,r],t,n-1,z,u,w,via(add(u,w),'hyp',rw(u,sumTerms(ps.slice(0,n-1).map((p,j)=>mul(bin(r,j),p))),prev,rw(w,mul(c,p),apply('faulhaber_fixed_term_value',[A,B,r,n-1,w,p,c],['hyp','hyp',choose(r,n-1)]),'ring'))))
}
for(let r=1;r<=5;r++){
 for(let n=1;n<=r;n++){
  const pp=ps.slice(0,n)
  lemma(prefixName(r,n),[A,B,...pp,z],[USum(A,B,r,n,z),...pp.map((p,j)=>entry(A,B,j,p))],eq(z,sumTerms(pp.map((p,j)=>mul(bin(r,j),p)))),fixedFold(A,B,r,pp,n,z))
 }
 const pp=ps.slice(0,r),qq=qs.slice(0,r)
 const cv=invoke([i,x,h],[le(i,5),USum(A,B,i,i,x),USum(Cc,D,i,i,h)],eq(x,add(h,mul(i,F))),[r,X,Y],[witness(5-r,'ring'),'hyp','hyp'])
 const rwP=apply('faulhaber_fixed_row_'+r,[A,B,...pp,X]),rwQ=apply('faulhaber_fixed_row_'+r,[Cc,D,...qq,Y])
 lemma('faulhaber_fixed_row_balance_'+r,[A,B,Cc,D,F,...pp,...qq],[UniformConv(A,B,Cc,D,5,F),...pp.map((p,j)=>entry(A,B,j,p)),...qq.map((q,j)=>entry(Cc,D,j,q))],eq(weighted(r,pp),add(weighted(r,qq),mul(r,F))),
 obtain(X,USum(A,B,r,r,X),use('faulhaber_uniform_total',A,B,r,r),obtain(Y,USum(Cc,D,r,r,Y),use('faulhaber_uniform_total',Cc,D,r,r),via(X,sym(rwP),add(Y,mul(r,F)),cv,rw(Y,weighted(r,qq),rwQ,'ring')))))
}
const den=[1,2,6,1,30],coeff=[1,1,1,0,-1],scale=[1,1,2,6,6]
const rel=j=>j===0?eq(ps[0],add(qs[0],F)):j===3?eq(ps[3],qs[3]):j===4?eq(add(mul(30,ps[4]),F),mul(30,qs[4])):eq(mul(den[j],ps[j]),add(mul(den[j],qs[j]),F))
const rowEq=r=>eq(weighted(r,ps),add(weighted(r,qs),mul(r,F)))
const priorLeft=j=>j===0||j===3?ps[j]:mul(den[j],ps[j])
const priorRight=j=>j===0?add(qs[0],F):j===3?qs[j]:add(mul(den[j],qs[j]),F)
for(let j=0;j<5;j++){
 const r=j+1,scl=scale[j],a=scl*bin(r,j)
 const earlierTerms=Array.from({length:j},(_,k)=>mul(scl*bin(r,k)/den[k],priorLeft(k)))
 const P=weighted(r,ps),Q=weighted(r,qs),L=sumTerms([...earlierTerms,mul(a,ps[j])]),R=mul(scl,add(Q,mul(r,F)))
 const extra=Array.from({length:j},(_,k)=>scl*bin(r,k)/den[k]*coeff[k]).reduce((a,b)=>a+b,0)
 const common=add(sumTerms(qs.slice(0,j).map((q,k)=>mul(scl*bin(r,k),q))),mul(Math.min(extra,scl*r),F))
 const l=add(mul(a,ps[j]),mul(Math.max(0,extra-scl*r),F)),rr=add(mul(a,qs[j]),mul(Math.max(0,scl*r-extra),F))
 let rewrite='ring';for(let k=j-1;k>=0;k--)rewrite=rw(priorLeft(k),priorRight(k),'hyp',rewrite)
 const scaled=congr(x,mul(scl,x),P,add(Q,mul(r,F)),'hyp')
 const raw=addCan(l,rr,common,via(L,rewrite,mul(scl,P),'ring',R,scaled,'ring'))
 let result
 if(j===3)result=mulCancel(ps[j],qs[j],a,via(l,'ring',rr,raw,'ring'),intro(mp(eq(0,a),ne(0,a,posSucc(a-1)),sym())))
 else result=via(l,'ring',rr,raw,'ring')
 lemma('faulhaber_fixed_solve_'+j,[F,...ps.slice(0,r),...qs.slice(0,r)],[rowEq(r),...Array.from({length:j},(_,i)=>rel(i))],rel(j),result)
}
const fixedFields=[Uniform(5,F,A,B,Cc,D),...ps.map((p,j)=>entry(A,B,j,p)),...qs.map((q,j)=>entry(Cc,D,j,q)),...ps.map((_,j)=>rel(j))]
export const FixedBern=exists([F,A,B,Cc,D,...ps,...qs],conj(...fixedFields))
let body=witnesses([F,A,B,Cc,D,...ps,...qs],pack(...fixedFields.map(()=> 'hyp')))
for(let j=4;j>=0;j--)body=have(rel(j),apply('faulhaber_fixed_solve_'+j,[F,...ps.slice(0,j+1),...qs.slice(0,j+1)]),body)
for(let r=5;r>=1;r--)body=have(rowEq(r),apply('faulhaber_fixed_row_balance_'+r,[A,B,Cc,D,F,...ps.slice(0,r),...qs.slice(0,r)]),body)
body=have(UniformConv(A,B,Cc,D,5,F),apply('faulhaber_uniform_conv_project',[5,F,A,B,Cc,D]),body)
for(let j=4;j>=0;j--){body=obtain(qs[j],entry(Cc,D,j,qs[j]),readEntry(Cc,D,j),body);body=obtain(ps[j],entry(A,B,j,ps[j]),readEntry(A,B,j),body)}
lemma('faulhaber_fixed_bernoulli',[],[],FixedBern,obtainAll([F,A,B,Cc,D],Uniform(5,F,A,B,Cc,D),apply('faulhaber_uniform_bundle_total',[5]),body))
const pf=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((t,h)=>imp(h,t),e.goal))}
lemma('faulhaber_complete_fixed_bernoulli',[],[],and(pf('bernoulli_graph_bundle'),FixedBern),both(use('bernoulli_graph_bundle'),use('faulhaber_fixed_bernoulli')))
