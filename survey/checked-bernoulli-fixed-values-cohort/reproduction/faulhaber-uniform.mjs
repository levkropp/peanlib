import {Coeff} from './bernoulli-coeff.mjs'
import {Term,Sum} from './bernoulli-fold.mjs'
import {Bern,Row,Valid} from './bernoulli-trace.mjs'
import {WTerm,WSum} from './faulhaber-weight.mjs'
import {linearSumLaw} from './faulhaber-fold-laws.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,timesLt,cancelMulLt,posSucc,posMul,posPred} from '../tools/order.mjs'
import {factorial as F,choose as C} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readFact,sameFact} from '../tools/recursion.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose} from '../tools/choose.mjs'
import {factPos} from '../tools/fact.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
import {tabulate,tabulated,totalOn,realize,valid,readValid} from '../tools/tabulate.mjs'
const [a,b,c,d,A,B,Cc,D,m,n,r,i,z,t,x,y,H,h,g,f,Fm,P,Q,U,W,p,q,j,k,L,X,Y]=vars('a b c d A B C D m n r i z t x y H h g f Fm P Q U W p q j k L X Y')
const baseTerm=(a,b,m)=>(i,z)=>WTerm(a,b,m,i,i,z)
export const Base=(a,b,m,A,B)=>valid(baseTerm(a,b,m),A,B,m)
tabulate('faulhaber_base_tabulate',[a,b,m],baseTerm(a,b,m))
lemma('faulhaber_base_total',[a,b,m],[],exists([A,B],Base(a,b,m,A,B)),tabulated('faulhaber_base_tabulate',[a,b,m],baseTerm(a,b,m),m,gen(i,intro(apply('faulhaber_wterm_total',[a,b,m,i,i])))))
export const UTerm=(A,B,r,i,z)=>{const [x,h]=vars('value choose');return exists([x,h],conj(entry(A,B,i,x),C(r,i,h),eq(z,mul(x,h))))}
const fields=(A,B,r,i,z,x,h)=>[entry(A,B,i,x),C(r,i,h),eq(z,mul(x,h))]
const term=(A,B,r)=>(i,z)=>UTerm(A,B,r,i,z)
const openT=(A,B,r,i,z,x,h,body,pr='hyp')=>obtainAll([x,h],conj(...fields(A,B,r,i,z,x,h)),pr,unpack(fields(A,B,r,i,z,x,h),'hyp',body))
lemma('faulhaber_uterm_total',[A,B,r,i],[],ex(z,UTerm(A,B,r,i,z)),obtain(x,entry(A,B,i,x),readEntry(A,B,i),readChoose(r,i,h,witnesses([mul(x,h),x,h],pack('hyp','hyp','ring')))))
const uq=via(mul(x,h),'hyp',mul(y,H),rw(x,y,sameEntry(A,B,i,x,y),rw(h,H,sameChoose(r,i,h,H),'ring')),sym())
lemma('faulhaber_uterm_unique',[A,B,r,i,z,t],[UTerm(A,B,r,i,z),UTerm(A,B,r,i,t)],eq(z,t),openT(A,B,r,i,z,x,h,openT(A,B,r,i,t,y,H,uq)))
summation('faulhaber_uniform',[A,B,r],term(A,B,r),i=>apply('faulhaber_uterm_total',[A,B,r,i]),(i,z,t)=>apply('faulhaber_uterm_unique',[A,B,r,i,z,t]))
export const USum=(A,B,r,l,z)=>sum(term(A,B,r),l,z)
const wbase=readValid(baseTerm(a,b,m),A,B,m,i,x,'hyp','hyp','hyp')
const rowVal=apply('faulhaber_wterm_value',[a,b,m,r,i,t,Fm,g,h,p])
const baseVal=apply('faulhaber_wterm_value',[a,b,m,i,i,x,Fm,g,H,p],['hyp',wbase,'hyp','hyp','hyp','hyp'])
const self=apply('nat_choose_self',[i,H]);const eqBase=via(mul(mul(Fm,H),p),baseVal,rw(H,1,self,'ring'))
const totalEq=via(mul(mul(x,h),g),rw(z,mul(x,h),'hyp','ring'),mul(mul(x,g),h),'ring',mul(mul(Fm,p),h),rw(mul(x,g),mul(Fm,p),eqBase,'ring'),mul(mul(Fm,h),p),'ring',sym(rowVal))
const cellEq=mulCancel(z,t,g,totalEq,intro(mp(eq(0,g),ne(0,g,factPos(s(i),g)),sym())))
lemma('faulhaber_uniform_cell',[a,b,m,A,B,r,i,z,t,Fm],[lt(i,m),Base(a,b,m,A,B),F(m,Fm),UTerm(A,B,r,i,z),WTerm(a,b,m,r,i,t)],eq(z,t),openT(A,B,r,i,z,x,h,readFact(s(i),g,readChoose(i,i,H,obtain(p,entry(a,b,i,p),readEntry(a,b,i),cellEq)))))
const uGraph={name:'faulhaber_uniform',params:[A,B,r],term:term(A,B,r)},wGraph={name:'faulhaber_weighted',params:[a,b,m,r],term:(i,z)=>WTerm(a,b,m,r,i,z)}
linearSumLaw('faulhaber_uniform_transport',[a,b,m,A,B,r],[uGraph,wGraph],z=>z[0],z=>z[1])
const pt=L=>{const [i,z,t]=vars('idx z t');return every([i,z,t],impl(lt(i,L),UTerm(A,B,r,i,z),WTerm(a,b,m,r,i,t),eq(z,t)))}
const pp=gens([i,z,t],intros(3,apply('faulhaber_uniform_cell',[a,b,m,A,B,r,i,z,t,Fm],[ltLe(i,L,m,'hyp','hyp'),'hyp','hyp','hyp','hyp'])))
const [II,XX,YY]=vars('foldLength x y');const tr=invoke([XX,YY],[USum(A,B,r,L,XX),WSum(a,b,m,r,L,YY)],eq(XX,YY),[X,Y],['hyp','hyp'],mp(pt(L),spec(II,imp(pt(II),every([XX,YY],impl(USum(A,B,r,II,XX),WSum(a,b,m,r,II,YY),eq(XX,YY)))),L,use('faulhaber_uniform_transport',a,b,m,A,B,r)),pp))
lemma('faulhaber_uniform_sum_eq',[a,b,m,A,B,r,L,X,Y,Fm],[le(L,m),Base(a,b,m,A,B),F(m,Fm),USum(A,B,r,L,X),WSum(a,b,m,r,L,Y)],eq(X,Y),tr)
const [jj,ppp,qqq]=vars('valid j p q');const vw=gens([i,x,y],intros(3,invoke([jj,ppp,qqq],[lt(jj,m),entry(a,b,jj,ppp),entry(c,d,jj,qqq)],Row(a,b,c,d,jj,ppp,qqq),[i,x,y],[ltLe(i,s(n),m,'hyp','hyp'),'hyp','hyp'])))
const wconv=apply('faulhaber_weighted_convolution',[a,b,c,d,m,n,p,q,Fm,U,W],['hyp',vw,'hyp','hyp','hyp','hyp','hyp'])
const pEq=apply('faulhaber_uniform_sum_eq',[a,b,m,A,B,s(n),s(n),X,U,Fm]),qEq=apply('faulhaber_uniform_sum_eq',[c,d,m,Cc,D,s(n),s(n),Y,W,Fm])
const conv=via(U,pEq,add(W,mul(s(n),Fm)),wconv,rw(W,Y,sym(qEq),'ring'))
lemma('faulhaber_uniform_convolution_step',[a,b,c,d,m,A,B,Cc,D,n,Fm,X,Y],[lt(n,m),Valid(a,b,c,d,m),Base(a,b,m,A,B),Base(c,d,m,Cc,D),F(m,Fm),USum(A,B,s(n),s(n),X),USum(Cc,D,s(n),s(n),Y)],eq(X,add(Y,mul(s(n),Fm))),
 obtain(p,entry(a,b,n,p),readEntry(a,b,n),obtain(q,entry(c,d,n,q),readEntry(c,d,n),obtain(U,WSum(a,b,m,s(n),s(n),U),use('faulhaber_weighted_total',a,b,m,s(n),s(n)),obtain(W,WSum(c,d,m,s(n),s(n),W),use('faulhaber_weighted_total',c,d,m,s(n),s(n)),conv)))))
export const UniformConv=(A,B,Cc,D,m,Fm)=>{const [r,X,Y]=vars('row sumP sumN');return every([r,X,Y],impl(le(r,m),USum(A,B,r,r,X),USum(Cc,D,r,r,Y),eq(X,add(Y,mul(r,Fm)))))}
const zcase=via(0,apply('faulhaber_uniform_zero',[A,B,0,X],[change(t=>USum(A,B,t,t,X),r,0,'hyp','hyp')]),rw(Y,0,apply('faulhaber_uniform_zero',[Cc,D,0,Y],[change(t=>USum(Cc,D,t,t,Y),r,0,'hyp','hyp')]),rw(r,0,'hyp','ring')))
const successor=obtain(n,eq(r,s(n)),posPred(r,strict(0,r,zero(r),intro(mp(eq(r,0),'hyp',sym())))),rw(r,s(n),'hyp',apply('faulhaber_uniform_convolution_step',[a,b,c,d,m,A,B,Cc,D,n,Fm,X,Y],[change(t=>le(t,m),r,s(n),'hyp','hyp'),'hyp','hyp','hyp','hyp',change(t=>USum(A,B,t,t,X),r,s(n),'hyp','hyp'),change(t=>USum(Cc,D,t,t,Y),r,s(n),'hyp','hyp')])))
const whole=gens([r,X,Y],intros(3,cases(eq(X,add(Y,mul(r,Fm))),eq(r,0),zcase,successor)))
lemma('faulhaber_uniform_convolution',[a,b,c,d,m,A,B,Cc,D,Fm],[Valid(a,b,c,d,m),Base(a,b,m,A,B),Base(c,d,m,Cc,D),F(m,Fm)],UniformConv(A,B,Cc,D,m,Fm),whole)
export const Uniform=(m,Fm,A,B,Cc,D)=>{const [a,b,c,d]=vars('trace a b c d');return exists([a,b,c,d],conj(Valid(a,b,c,d,m),Base(a,b,m,A,B),Base(c,d,m,Cc,D),F(m,Fm),UniformConv(A,B,Cc,D,m,Fm)))}
lemma('faulhaber_uniform_bundle_total',[m],[],exists([Fm,A,B,Cc,D],Uniform(m,Fm,A,B,Cc,D)),
 readFact(m,Fm,obtainAll([a,b,c,d],Valid(a,b,c,d,m),spec(n,exists([a,b,c,d],Valid(a,b,c,d,n)),m,use('bernoulli_trace_total')),obtainAll([A,B],Base(a,b,m,A,B),apply('faulhaber_base_total',[a,b,m]),obtainAll([Cc,D],Base(c,d,m,Cc,D),apply('faulhaber_base_total',[c,d,m]),witnesses([Fm,A,B,Cc,D,a,b,c,d],pack('hyp','hyp','hyp','hyp',apply('faulhaber_uniform_convolution',[a,b,c,d,m,A,B,Cc,D,Fm]))))))))
