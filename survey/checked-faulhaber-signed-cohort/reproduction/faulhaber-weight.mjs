import {Coeff} from './bernoulli-coeff.mjs'
import {Term,Sum} from './bernoulli-fold.mjs'
import {Bern,Row,Valid} from './bernoulli-trace.mjs'
import {linearSumLaw} from './faulhaber-fold-laws.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {factorial as F,choose as C,quotient as Q} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readFact,sameFact} from '../tools/recursion.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose} from '../tools/choose.mjs'
import {factPos,stepFact} from '../tools/fact.mjs'
import {readQ} from '../tools/log-division.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
const [m,n,i,r,a,b,c,d,z,t,f,g,q,h,vv,Fm,Fn,G,H,V,Fb,Gb,Qb,Hb,Vb,U,W,Pp,Pq,X,Y,A,B,xx,yy,zz,k]=vars('m n i row a b c d z t f g q h v Fm Fn G H V Fb Gb Qb Hb Vb U W Pp Pq X Y A B xx yy zz k')
export const WTerm=(a,b,m,r,i,z)=>{const [f,g,q,h,v]=vars('denCommon denLocal quotient choose value');return exists([f,g,q,h,v],conj(F(m,f),F(s(i),g),Q(f,g,q),C(r,i,h),entry(a,b,i,v),eq(z,mul(mul(q,h),v))))}
const fields=(a,b,m,r,i,z,f,g,q,h,v)=>[F(m,f),F(s(i),g),Q(f,g,q),C(r,i,h),entry(a,b,i,v),eq(z,mul(mul(q,h),v))]
const term=(a,b,m,r)=>(i,z)=>WTerm(a,b,m,r,i,z)
const openT=(a,b,m,r,i,z,f,g,q,h,v,body,pr='hyp')=>obtainAll([f,g,q,h,v],conj(...fields(a,b,m,r,i,z,f,g,q,h,v)),pr,unpack(fields(a,b,m,r,i,z,f,g,q,h,v),'hyp',body))
lemma('faulhaber_wterm_total',[a,b,m,r,i],[],ex(z,WTerm(a,b,m,r,i,z)),
 readFact(m,f,readFact(s(i),g,readQ(f,g,q,readChoose(r,i,h,obtain(vv,entry(a,b,i,vv),readEntry(a,b,i),witnesses([mul(mul(q,h),vv),f,g,q,h,vv],pack('hyp','hyp','hyp','hyp','hyp','rfl'))))))))
const eqF=sameFact(m,f,Fb),eqG=sameFact(s(i),g,Gb),eqQ=apply('quotient_unique',[f,g,q,Qb],['hyp',change(t=>Q(f,t,Qb),Gb,g,sym(eqG),change(t=>Q(t,Gb,Qb),Fb,f,sym(eqF),'hyp'))]),eqH=sameChoose(r,i,h,Hb),eqV=sameEntry(a,b,i,vv,Vb)
const unique=via(mul(mul(q,h),vv),'hyp',mul(mul(Qb,Hb),Vb),rw(q,Qb,eqQ,rw(h,Hb,eqH,rw(vv,Vb,eqV,'ring'))),sym())
lemma('faulhaber_wterm_unique',[a,b,m,r,i,z,t],[WTerm(a,b,m,r,i,z),WTerm(a,b,m,r,i,t)],eq(z,t),openT(a,b,m,r,i,z,f,g,q,h,vv,openT(a,b,m,r,i,t,Fb,Gb,Qb,Hb,Vb,unique)))
summation('faulhaber_weighted',[a,b,m,r],term(a,b,m,r),i=>apply('faulhaber_wterm_total',[a,b,m,r,i]),(i,z,t)=>apply('faulhaber_wterm_unique',[a,b,m,r,i,z,t]))
export const WSum=(a,b,m,r,l,z)=>sum(term(a,b,m,r),l,z)
const eqFm=sameFact(m,f,Fm),eqG0=sameFact(s(i),g,G),eqH0=sameChoose(r,i,h,H),eqV0=sameEntry(a,b,i,vv,V)
const qExact=apply('bernoulli_quotient_factorial_exact',[m,i,f,g,q])
const value=via(mul(mul(mul(q,h),vv),g),rw(z,mul(mul(q,h),vv),'hyp',rw(G,g,sym(eqG0),'ring')),mul(mul(mul(g,q),h),vv),'ring',mul(mul(f,h),vv),rw(mul(g,q),f,qExact,'ring'),rw(f,Fm,eqFm,rw(h,H,eqH0,rw(vv,V,eqV0,'ring'))))
lemma('faulhaber_wterm_value',[a,b,m,r,i,z,Fm,G,H,V],[lt(i,m),WTerm(a,b,m,r,i,z),F(m,Fm),F(s(i),G),C(r,i,H),entry(a,b,i,V)],eq(mul(z,G),mul(mul(Fm,H),V)),openT(a,b,m,r,i,z,f,g,q,h,vv,value))
const tfields=[entry(a,b,i,V),Coeff(n,i,k),eq(t,mul(k,V))]
const zVal=apply('faulhaber_wterm_value',[a,b,m,s(n),i,z,Fm,G,H,V],[ltLe(i,n,m,'hyp',weaken(n,m,'hyp')),'hyp','hyp','hyp','hyp','hyp'])
const kVal=apply('bernoulli_coeff_factorial_scale',[n,i,k,Fn,G,H])
const tVal=via(mul(mul(k,V),G),rw(t,mul(k,V),'hyp','ring'),mul(mul(k,G),V),'ring',rw(mul(k,G),mul(Fn,H),kVal,'ring'))
const scaleEq=via(mul(mul(z,G),Fn),'ring',mul(mul(mul(Fm,H),V),Fn),rw(mul(z,G),mul(mul(Fm,H),V),zVal,'ring'),mul(Fm,mul(mul(Fn,H),V)),'ring',mul(Fm,mul(t,G)),rw(mul(mul(Fn,H),V),mul(t,G),sym(tVal),'ring'),'ring')
const scCancel=mulCancel(mul(z,Fn),mul(Fm,t),G,scaleEq,intro(mp(eq(0,G),ne(0,G,factPos(s(i),G)),sym())))
lemma('faulhaber_weight_scale_cell',[a,b,m,n,i,z,t,Fm,Fn],[lt(i,n),lt(n,m),WTerm(a,b,m,s(n),i,z),Term(a,b,n,i,t),F(m,Fm),F(n,Fn)],eq(mul(z,Fn),mul(Fm,t)),
 obtainAll([V,k],conj(...tfields),'hyp',unpack(tfields,'hyp',readFact(s(i),G,readChoose(s(n),i,H,scCancel)))))
const hDown=via(add(n,1),apply('nat_choose_succ_self_right',[n,H],[change(t=>C(t,n,H),s(n),add(n,1),'ring','hyp')]),'ring')
const vz=apply('faulhaber_wterm_value',[a,b,m,s(n),n,z,Fm,G,H,V])
const gVal=sameFact(s(n),G,mul(s(n),Fn),'hyp',stepFact(n,Fn))
const lastEq=via(mul(z,G),rw(G,mul(s(n),Fn),gVal,'ring'),mul(mul(Fm,H),V),vz,rw(H,s(n),hDown,'ring'))
const lastCancel=mulCancel(mul(z,Fn),mul(Fm,V),s(n),lastEq,intro(mp(eq(0,s(n)),ne(0,s(n),posSucc(n)),sym())))
lemma('faulhaber_weight_last',[a,b,m,n,z,Fm,Fn,V],[lt(n,m),WTerm(a,b,m,s(n),n,z),entry(a,b,n,V),F(m,Fm),F(n,Fn)],eq(mul(z,Fn),mul(Fm,V)),readFact(s(n),G,readChoose(s(n),n,H,lastCancel)))
const wa={name:'faulhaber_weighted',params:[a,b,m,s(n)],term:term(a,b,m,s(n))},ba={name:'bernoulli_fold',params:[a,b,n],term:(i,z)=>Term(a,b,n,i,z)}
linearSumLaw('faulhaber_weight_scale_fold',[a,b,m,n,Fm,Fn],[wa,ba],x=>mul(x[0],Fn),x=>mul(Fm,x[1]))
const ScalePair=(a,b,m,n,Fm,Fn)=>{const [i,z,t]=vars('i z t');return every([i,z,t],impl(lt(i,n),WTerm(a,b,m,s(n),i,z),Term(a,b,n,i,t),eq(mul(z,Fn),mul(Fm,t))))}
const sFold=(a,b,m,n,Fm,Fn,U,X)=>{const [j,z,t]=vars('j z t');const h=gens([j,z,t],intros(3,apply('faulhaber_weight_scale_cell',[a,b,m,n,j,z,t,Fm,Fn])));const [L,Y,Z]=vars('L Y Z');const point=L=>{const [i,z,t]=vars('i z t');return every([i,z,t],impl(lt(i,L),WTerm(a,b,m,s(n),i,z),Term(a,b,n,i,t),eq(mul(z,Fn),mul(Fm,t))))};return invoke([Y,Z],[WSum(a,b,m,s(n),n,Y),Sum(a,b,n,n,Z)],eq(mul(Y,Fn),mul(Fm,Z)),[U,X],['hyp','hyp'],mp(point(n),spec(L,imp(point(L),every([Y,Z],impl(WSum(a,b,m,s(n),L,Y),Sum(a,b,n,L,Z),eq(mul(Y,Fn),mul(Fm,Z))))),n,use('faulhaber_weight_scale_fold',a,b,m,n,Fm,Fn)),h))}
const rowParts=[F(s(n),f),Sum(a,b,n,n,U),Sum(c,d,n,n,W),eq(add(Pp,U),add(Pq,add(f,W)))]
const rowAt=invoke([i,xx,yy],[lt(i,s(n)),entry(a,b,i,xx),entry(c,d,i,yy)],Row(a,b,c,d,i,xx,yy),[n,Pp,Pq],[refl(s(n)),'hyp','hyp'])
const sx=sFold(a,b,m,n,Fm,Fn,A,U),sy=sFold(c,d,m,n,Fm,Fn,B,W)
const lx=apply('faulhaber_weight_last',[a,b,m,n,xx,Fm,Fn,Pp]),ly=apply('faulhaber_weight_last',[c,d,m,n,yy,Fm,Fn,Pq])
const fstep=sameFact(s(n),f,mul(s(n),Fn),'hyp',stepFact(n,Fn))
const bal=eq(add(Pp,U),add(Pq,add(f,W)))
const weightedEq=via(mul(add(A,xx),Fn),rw(X,add(A,xx),'hyp','ring'),add(mul(A,Fn),mul(xx,Fn)),'ring',add(mul(Fm,U),mul(Fm,Pp)),rw(mul(A,Fn),mul(Fm,U),sx,rw(mul(xx,Fn),mul(Fm,Pp),lx,'ring')),mul(Fm,add(Pp,U)),'ring',mul(Fm,add(Pq,add(f,W))),rw(bal[1],bal[2],'hyp','ring'),add(add(mul(Fm,W),mul(Fm,Pq)),mul(Fm,f)),'ring',add(add(mul(B,Fn),mul(yy,Fn)),mul(Fm,mul(s(n),Fn))),rw(mul(Fm,W),mul(B,Fn),sym(sy),rw(mul(Fm,Pq),mul(yy,Fn),sym(ly),rw(f,mul(s(n),Fn),fstep,'ring'))),mul(add(add(B,yy),mul(s(n),Fm)),Fn),'ring',rw(add(B,yy),Y,sym(),'ring'))
const result=mulCancel(X,add(Y,mul(s(n),Fm)),Fn,weightedEq,intro(mp(eq(0,Fn),ne(0,Fn,factPos(n,Fn)),sym())))
lemma('faulhaber_weighted_convolution',[a,b,c,d,m,n,Pp,Pq,Fm,X,Y],[lt(n,m),Valid(a,b,c,d,s(n)),entry(a,b,n,Pp),entry(c,d,n,Pq),F(m,Fm),WSum(a,b,m,s(n),s(n),X),WSum(c,d,m,s(n),s(n),Y)],eq(X,add(Y,mul(s(n),Fm))),
 readFact(n,Fn,unpack([eq(mul(Pp,Pq),0),exists([f,U,W],conj(...rowParts))],rowAt,obtainAll([f,U,W],conj(...rowParts),'hyp',unpack(rowParts,'hyp',peel('faulhaber_weighted',[a,b,m,s(n)],term(a,b,m,s(n)),n,X,A,xx,peel('faulhaber_weighted',[c,d,m,s(n)],term(c,d,m,s(n)),n,Y,B,yy,result)))))))
