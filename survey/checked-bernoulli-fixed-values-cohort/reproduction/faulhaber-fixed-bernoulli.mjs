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
 if(n===1&&r>1)return via(ps[0],apply('faulhaber_odd_first_sum',[A,B,r,z,ps[0]]),'ring')
 if(n===2)return via(add(ps[0],mul(r,ps[1])),apply('faulhaber_odd_second_sum',[A,B,r,z,ps[0],ps[1]]),'ring')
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
const N=n=>n<=6?n:n%2?add(mul(2,N(Math.floor(n/2))),1):mul(2,N(n/2))
const den=[1,2,6,1,30],coeff=[1,1,1,0,-1],scale=[1,1,2,1,6]
const rel=j=>j===0?eq(ps[0],add(qs[0],F)):j===3?eq(ps[3],qs[3]):j===4?eq(add(mul(30,ps[4]),F),mul(30,qs[4])):eq(mul(den[j],ps[j]),add(mul(den[j],qs[j]),F))
const rowEq=r=>eq(weighted(r,ps),add(weighted(r,qs),mul(r,F)))
const priorLeft=j=>j===0||j===3?ps[j]:mul(den[j],ps[j])
const priorRight=j=>j===0?add(qs[0],F):j===3?qs[j]:add(mul(den[j],qs[j]),F)
for(let j=0;j<4;j++){
 const r=j+1,scl=scale[j],a=scl*bin(r,j)
 const earlierTerms=Array.from({length:j},(_,k)=>mul(N(scl*bin(r,k)/den[k]),priorLeft(k)))
 const P=weighted(r,ps),Q=weighted(r,qs),L=sumTerms([...earlierTerms,mul(N(a),ps[j])]),R=mul(scl,add(Q,mul(r,F)))
 const extra=Array.from({length:j},(_,k)=>scl*bin(r,k)/den[k]*coeff[k]).reduce((a,b)=>a+b,0)
 const common=add(sumTerms(qs.slice(0,j).map((q,k)=>mul(N(scl*bin(r,k)),q))),mul(N(Math.min(extra,scl*r)),F))
 const l=add(mul(N(a),ps[j]),mul(N(Math.max(0,extra-scl*r)),F)),rr=add(mul(N(a),qs[j]),mul(N(Math.max(0,scl*r-extra)),F))
 let rewrite='ring';for(let k=j-1;k>=0;k--)rewrite=rw(priorLeft(k),priorRight(k),'hyp',rewrite)
 const scaled=congr(x,mul(scl,x),P,add(Q,mul(r,F)),'hyp')
 const raw=addCan(l,rr,common,via(L,rewrite,mul(scl,P),'ring',R,scaled,'ring'))
 let result
 if(j===3)result=mulCancel(ps[j],qs[j],a,via(l,'ring',rr,raw,'ring'),intro(mp(eq(0,a),ne(0,a,posSucc(a-1)),sym())))
 else result=via(l,'ring',rr,raw,'ring')
 lemma('faulhaber_fixed_solve_'+j,[F,...ps.slice(0,r),...qs.slice(0,r)],[rowEq(r),...Array.from({length:j},(_,i)=>rel(i))],rel(j),result)
}
// Reduce the largest row before multiplying by six: remove the exact
// zero-index and index-three contributions and keep the remaining factors grouped.
const [a,b,c,d,v0]=vars('a b c d v0')
lemma('faulhaber_fixed_sum_swap4',[a,b,c,d],[],eq(add(add(a,b),add(c,d)),add(add(a,add(b,d)),c)),'ring')
lemma('faulhaber_fixed_sum_swap3',[a,b,c],[],eq(add(add(a,b),c),add(add(a,c),b)),'ring')
const Tp=add(add(ps[1],mul(2,ps[2])),ps[4]),Tq=add(add(qs[1],mul(2,qs[2])),qs[4])
const base5=add(add(qs[0],mul(10,qs[3])),F)
const reduced=eq(mul(5,Tp),add(mul(5,Tq),mul(4,F)))
const reduce=addCan(mul(5,Tp),add(mul(5,Tq),mul(4,F)),base5,
 via(weighted(5,ps),rw(ps[0],add(qs[0],F),'hyp',rw(ps[3],qs[3],'hyp','ring')),add(weighted(5,qs),mul(5,F)),'hyp','ring'))
lemma('faulhaber_fixed_row5_reduced',[F,...ps,...qs],[rowEq(5),rel(0),rel(3)],reduced,reduce)
const left6=add(add(mul(6,ps[1]),mul(12,ps[2])),mul(6,ps[4]))
const UQ=add(mul(6,qs[1]),mul(12,qs[2])),right6=add(UQ,mul(6,qs[4]))
const pos6=add(add(UQ,mul(5,F)),mul(6,ps[4]))
const six1=eq(mul(6,ps[1]),add(mul(6,qs[1]),mul(3,F)))
const six2=eq(mul(12,ps[2]),add(mul(12,qs[2]),mul(2,F)))
const six1p=via(mul(3,mul(2,ps[1])),'ring',mul(3,add(mul(2,qs[1]),F)),congr(v0,mul(3,v0),mul(2,ps[1]),add(mul(2,qs[1]),F),'hyp'),'ring')
const six2p=via(mul(2,mul(6,ps[2])),'ring',mul(2,add(mul(6,qs[2]),F)),congr(v0,mul(2,v0),mul(6,ps[2]),add(mul(6,qs[2]),F),'hyp'),'ring')
const new6=via(left6,'ring',rw(mul(6,ps[1]),add(mul(6,qs[1]),mul(3,F)),'hyp',rw(mul(12,ps[2]),add(mul(12,qs[2]),mul(2,F)),'hyp','ring')))
const mulSwap=(a,b,x)=>via(mul(mul(a,b),x),sym(use('mul_assoc',a,b,x)),mul(mul(b,a),x),congr(v0,mul(v0,x),mul(a,b),mul(b,a),use('mul_comm',a,b)),use('mul_assoc',b,a,x))
const mulConst=(a,b,x)=>via(mul(mul(a,b),x),sym(use('mul_assoc',a,b,x)),congr(v0,mul(v0,x),mul(a,b),a*b,'ring'))
const sumScale=(a,b,c)=>use('mul_add',a,b,c)
const big=eq(mul(5,pos6),add(mul(5,right6),mul(24,F)))
const bigp=via(mul(5,mul(6,Tp)),congr(v0,mul(5,v0),pos6,mul(6,Tp),sym('hyp')),
 mul(6,mul(5,Tp)),mulSwap(5,6,Tp),
 mul(6,add(mul(5,Tq),mul(4,F))),congr(v0,mul(6,v0),mul(5,Tp),add(mul(5,Tq),mul(4,F)),'hyp'),
 add(mul(6,mul(5,Tq)),mul(6,mul(4,F))),sumScale(6,mul(5,Tq),mul(4,F)),
 rw(mul(6,mul(5,Tq)),mul(5,mul(6,Tq)),mulSwap(6,5,Tq),
 rw(mul(6,Tq),right6,'ring',rw(mul(6,mul(4,F)),mul(24,F),mulConst(6,4,F),'rfl'))))
const sumExpandP=via(add(mul(5,add(UQ,mul(5,F))),mul(5,mul(6,ps[4]))),sumScale(5,add(UQ,mul(5,F)),mul(6,ps[4])),
 rw(mul(5,add(UQ,mul(5,F))),add(mul(5,UQ),mul(5,mul(5,F))),sumScale(5,UQ,mul(5,F)),
 rw(mul(5,mul(5,F)),mul(25,F),mulConst(5,5,F),rw(mul(5,mul(6,ps[4])),mul(30,ps[4]),mulConst(5,6,ps[4]),'rfl'))))
const sumExpandQ=via(add(mul(5,UQ),mul(5,mul(6,qs[4]))),sumScale(5,UQ,mul(6,qs[4])),rw(mul(5,mul(6,qs[4])),mul(30,qs[4]),mulConst(5,6,qs[4]),'rfl'))
const addF=via(mul(add(24,1),F),congr(v0,mul(v0,F),25,add(24,1),'ring'),add(mul(24,F),mul(1,F)),use('add_mul',24,1,F),rw(mul(1,F),F,use('one_mul',F),'rfl'))
const baseFinal=add(mul(5,UQ),mul(24,F)),curP=add(mul(30,ps[4]),F),curQ=mul(30,qs[4])
const cancelFinal=addCan(curP,curQ,baseFinal,
 via(add(add(mul(5,UQ),add(mul(24,F),F)),mul(30,ps[4])),apply('faulhaber_fixed_sum_swap4',[mul(5,UQ),mul(24,F),mul(30,ps[4]),F]),
 add(add(mul(5,UQ),mul(25,F)),mul(30,ps[4])),rw(add(mul(24,F),F),mul(25,F),sym(addF),'rfl'),
 mul(5,pos6),sym(sumExpandP),
 add(mul(5,right6),mul(24,F)),'hyp',
 add(add(mul(5,UQ),mul(30,qs[4])),mul(24,F)),rw(mul(5,right6),add(mul(5,UQ),mul(30,qs[4])),sumExpandQ,'rfl'),
 sym(apply('faulhaber_fixed_sum_swap3',[mul(5,UQ),mul(24,F),mul(30,qs[4])]))))
lemma('faulhaber_fixed_solve_4_reduced',[F,...ps,...qs],[reduced,rel(1),rel(2)],rel(4),
 have(six1,six1p,have(six2,six2p,have(eq(mul(6,Tp),pos6),new6,have(big,bigp,cancelFinal)))))
lemma('faulhaber_fixed_solve_4',[F,...ps,...qs],[rowEq(5),rel(0),rel(1),rel(2),rel(3)],rel(4),
 have(reduced,apply('faulhaber_fixed_row5_reduced',[F,...ps,...qs]),apply('faulhaber_fixed_solve_4_reduced',[F,...ps,...qs])))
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
