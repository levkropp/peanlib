import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {factorial as F,choose as C,power as P,sub as Sub} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose} from '../tools/choose.mjs'
import {readSub,zeroEq} from '../tools/log-division.mjs'
import {subEq} from '../tools/truncated.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
import {addCan,addRightCan} from '../tools/divisibility.mjs'
import {setPower} from '../tools/power.mjs'
const [a,b,c,d,m,n,p,x,i,k,z,vv,h,w,K,U,V,X,Y,t,q,r,S,A,B,ep,eh,ev,ew]=vars('a b c d m n p x i k z v h w K U V X Y t q r S A B ep eh ev ew')
export const PolyTerm=(a,b,m,x,i,z)=>{const [k,v,h,w]=vars('exp entry choose power');return exists([k,v,h,w],conj(Sub(m,i,k),entry(a,b,i,v),C(m,i,h),P(x,k,w),eq(z,mul(mul(v,h),w))))}
const termFields=(a,b,m,x,i,z,k,v,h,w)=>[Sub(m,i,k),entry(a,b,i,v),C(m,i,h),P(x,k,w),eq(z,mul(mul(v,h),w))]
const term=(a,b,m,x)=>(i,z)=>PolyTerm(a,b,m,x,i,z)
const f1=termFields(a,b,m,x,i,z,k,vv,h,w),f2=termFields(a,b,m,x,i,t,ep,ev,eh,ew)
const openT=(a,b,m,x,i,z,k,v,h,w,body,proof='hyp')=>obtainAll([k,v,h,w],conj(...termFields(a,b,m,x,i,z,k,v,h,w)),proof,unpack(termFields(a,b,m,x,i,z,k,v,h,w),'hyp',body))
lemma('faulhaber_polyterm_total',[a,b,m,x,i],[],ex(z,PolyTerm(a,b,m,x,i,z)),readSub(m,i,k,obtain(vv,entry(a,b,i,vv),readEntry(a,b,i),readChoose(m,i,h,readPower(x,k,w,witnesses([mul(mul(vv,h),w),k,vv,h,w],pack('hyp','hyp','hyp','hyp','rfl')))))))
const eqExp=apply('sub_unique',[m,i,k,ep])
const eqV=sameEntry(a,b,i,vv,ev),eqH=sameChoose(m,i,h,eh),eqW=samePower(x,k,w,ew,'hyp',change(t=>P(x,t,ew),ep,k,sym(eqExp),'hyp'))
const eu=via(mul(mul(vv,h),w),'hyp',mul(mul(ev,eh),ew),rw(vv,ev,eqV,rw(h,eh,eqH,rw(w,ew,eqW,'ring'))),sym())
lemma('faulhaber_polyterm_unique',[a,b,m,x,i,z,t],[PolyTerm(a,b,m,x,i,z),PolyTerm(a,b,m,x,i,t)],eq(z,t),openT(a,b,m,x,i,z,k,vv,h,w,openT(a,b,m,x,i,t,ep,ev,eh,ew,eu)))
summation('faulhaber_poly',[a,b,m,x],term(a,b,m,x),i=>apply('faulhaber_polyterm_total',[a,b,m,x,i]),(i,z,t)=>apply('faulhaber_polyterm_unique',[a,b,m,x,i,z,t]))
export const Poly=(a,b,m,x,n,z)=>sum(term(a,b,m,x),n,z)
const zeroW=gap(q,s(i),m,have(eq(k,s(q)),addCan(k,s(q),i,via(m,'hyp',add(s(i),q),sym(),'ring')),apply('power_zero_base',[q,w],[setPower(0,k,s(q),w,'hyp')])))
const zterm=via(mul(mul(vv,h),w),'hyp',rw(w,0,have(eq(add(i,k),m),subEq(m,i,k,weaken(i,m,'hyp')),zeroW),'ring'))
lemma('faulhaber_polyterm_zero',[a,b,m,i,z],[lt(i,m),PolyTerm(a,b,m,0,i,z)],eq(z,0),openT(a,b,m,0,i,z,k,vv,h,w,zterm))
const zp=L=>imp(le(L,m),all(z,imp(Poly(a,b,m,0,L,z),eq(z,0))))
const bz=intro(gen(z,intro(apply('faulhaber_poly_zero',[a,b,m,0,z]))))
const ih=invoke([t],[Poly(a,b,m,0,n,t)],eq(t,0),[U],['hyp'],mp(le(n,m),'hyp',weaken(n,m,'hyp')))
const zpstep=intro(gen(z,intro(peel('faulhaber_poly',[a,b,m,0],term(a,b,m,0),n,z,U,V,via(add(U,V),'hyp',rw(U,0,ih,rw(V,0,apply('faulhaber_polyterm_zero',[a,b,m,n,V],['hyp','hyp']),'ring')))))))
lemma('faulhaber_polynomial_zero',[a,b,m],[],all(n,zp(n)),induct(n,bz,zpstep))
const powTerm=p=>(i,z)=>P(i,p,z)
summation('faulhaber_powers',[p],powTerm(p),i=>readPower(i,p,z,witness(z,'hyp')),(i,z,t)=>samePower(i,p,z,t))
export const PowerSum=(p,n,z)=>sum(powTerm(p),n,z)
const M=s(p),D=mul(M,K)
const Pos=(n,z)=>Poly(a,b,M,n,M,z),Neg=(n,z)=>Poly(c,d,M,n,M,z)
export const Difference=(a,b,c,d,p,K)=>{let [n,U,V,X,Y,w]=vars('n p0 n0 p1 n1 power');return every([n,U,V,X,Y,w],impl(Poly(a,b,s(p),n,s(p),U),Poly(c,d,s(p),n,s(p),V),Poly(a,b,s(p),s(n),s(p),X),Poly(c,d,s(p),s(n),s(p),Y),P(n,p,w),eq(add(X,V),add(add(Y,U),mul(mul(s(p),K),w)))))}
const diff=Difference(a,b,c,d,p,K),prop=n=>{const [X,Y,S]=vars('X Y S');return every([X,Y,S],impl(Pos(n,X),Neg(n,Y),PowerSum(p,n,S),eq(X,add(Y,mul(D,S)))))}
const zpol=(a,b,X)=>invoke([z],[Poly(a,b,M,0,M,z)],eq(z,0),[X],['hyp'],mp(le(M,M),spec(n,zp(n),M,use('faulhaber_polynomial_zero',a,b,M)),refl(M))) // uses free a,b in zp; corrected below
const zeroPoly=(a,b,X)=>{const [L,z]=vars('L z');return invoke([z],[Poly(a,b,M,0,M,z)],eq(z,0),[X],['hyp'],mp(le(M,M),spec(L,imp(le(L,M),all(z,imp(Poly(a,b,M,0,L,z),eq(z,0)))),M,use('faulhaber_polynomial_zero',a,b,M)),refl(M)))}
const base=gens([X,Y,S],intros(3,via(0,zeroPoly(a,b,X),rw(Y,0,zeroPoly(c,d,Y),rw(S,0,apply('faulhaber_powers_zero',[p,S]),'ring')))))
const prev=invoke([ep,eh,ev],[Pos(n,ep),Neg(n,eh),PowerSum(p,n,ev)],eq(ep,add(eh,mul(D,ev))),[U,V,A])
const dd=invoke([i,ep,eh,ev,ew,t],[Pos(i,ep),Neg(i,eh),Pos(s(i),ev),Neg(s(i),ew),P(i,p,t)],eq(add(ev,eh),add(add(ew,ep),mul(D,t))),[n,U,V,X,Y,B])
const merged=via(add(add(Y,U),mul(D,B)),dd,add(add(Y,add(V,mul(D,A))),mul(D,B)),rw(U,add(V,mul(D,A)),prev,'ring'),add(add(Y,mul(D,add(A,B))),V),'ring',rw(add(A,B),S,sym(),'ring'))
const solve=addRightCan(X,add(Y,mul(D,S)),V,merged)
const step=gens([X,Y,S],intros(3,peel('faulhaber_powers',[p],powTerm(p),n,S,A,B,obtain(U,Pos(n,U),use('faulhaber_poly_total',a,b,M,n,M),obtain(V,Neg(n,V),use('faulhaber_poly_total',c,d,M,n,M),solve)))))
lemma('faulhaber_polynomial_telescope',[a,b,c,d,p,K],[diff],all(n,prop(n)),induct(n,base,step))
