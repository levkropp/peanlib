import './faulhaber-binomial.mjs'
import {AltTerm,AltSum} from './faulhaber-alternating.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,posSucc} from '../tools/order.mjs'
import {choose as C,sub as Sub,even as E} from '../tools/graphs.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose,outside} from '../tools/choose.mjs'
import {readSub} from '../tools/log-division.mjs'
import {subEq} from '../tools/truncated.mjs'
import {addCan,addRightCan,forward,reverse} from '../tools/divisibility.mjs'
import {sumEven,evenSum} from '../tools/even.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
const [r,i,j,k,l,g,h,a,b,c,d,e,z,t,x,y,U,V,W,X,Y,Z,K,L,A,B,H]=vars('r i j k l g h a b c d e z t x y U V W X Y Z K L A B H')
const altKey=S=>S===0?'faulhaber_even':'faulhaber_odd',key=S=>S===0?'faulhaber_kernel_even':'faulhaber_kernel_odd'
export const KTerm=(S,r,i,j,z)=>{const [a,b]=vars('alt choose inner choose');return exists([a,b],conj(AltTerm(S,r,j,a),C(j,i,b),eq(z,mul(a,b))))}
const fields=(S,r,i,j,z,a,b)=>[AltTerm(S,r,j,a),C(j,i,b),eq(z,mul(a,b))]
const openT=(S,r,i,j,z,a,b,body,pr='hyp')=>obtainAll([a,b],conj(...fields(S,r,i,j,z,a,b)),pr,unpack(fields(S,r,i,j,z,a,b),'hyp',body))
const term=(S,r,i)=>(j,z)=>KTerm(S,r,i,j,z)
export const KSum=(S,r,i,l,z)=>sum(term(S,r,i),l,z)
const parity=(even,i)=>even?E(i):neg(E(i))
const altFields=(S,r,j,z,a)=>[C(r,j,a),imp(parity(S===0,j),eq(z,a)),imp(parity(S!==0,j),eq(z,0))]
const openAlt=(S,r,j,z,a,body,pr='hyp')=>obtain(a,conj(...altFields(S,r,j,z,a)),pr,unpack(altFields(S,r,j,z,a),'hyp',body))
const sel=(S,r,j,z,a,h)=>mp(parity(S===0,j),'hyp',h),nosel=(S,r,j,z,a,h)=>mp(parity(S!==0,j),'hyp',h)
const plusParity=(i,k,ei,ek)=>{
 if(ei&&ek)return sumEven(i,k,both(intro('hyp'),intro('hyp')))
 if(!ei&&!ek)return sumEven(i,k,both(intro(absurd(mp(E(i),'hyp'))),intro(absurd(mp(E(k),'hyp')))))
 if(ei&&!ek)return intro(mp(E(k),'hyp',forward(E(i),E(k),evenSum(i,k))))
 return intro(mp(E(i),'hyp',reverse(E(i),E(k),evenSum(i,k))))
}
for(const S of [0,1]){
 const nm=key(S),am=altKey(S)
 lemma(nm+'_term_total',[r,i,j],[],ex(z,KTerm(S,r,i,j,z)),obtain(a,AltTerm(S,r,j,a),apply(am+'_term_total',[r,j]),readChoose(j,i,b,witnesses([mul(a,b),a,b],pack('hyp','hyp','ring')))))
 const uq=via(mul(a,b),'hyp',mul(c,d),rw(a,c,apply(am+'_term_unique',[r,j,a,c]),rw(b,d,sameChoose(j,i,b,d),'ring')),sym())
 lemma(nm+'_term_unique',[r,i,j,z,t],[KTerm(S,r,i,j,z),KTerm(S,r,i,j,t)],eq(z,t),openT(S,r,i,j,z,a,b,openT(S,r,i,j,t,c,d,uq)))
 summation(nm,[r,i],term(S,r,i),j=>apply(nm+'_term_total',[r,i,j]),(j,z,t)=>apply(nm+'_term_unique',[r,i,j,z,t]))
 lemma(nm+'_term_before',[r,i,j,z],[lt(j,i),KTerm(S,r,i,j,z)],eq(z,0),openT(S,r,i,j,z,a,b,via(mul(a,b),'hyp',rw(b,0,outside(j,i,b),'ring'))))
 const prop=l=>imp(le(l,i),all(z,imp(KSum(S,r,i,l,z),eq(z,0))))
 const base=intro(gen(z,intro(apply(nm+'_zero',[r,i,z]))))
 const ih=invoke([t],[KSum(S,r,i,l,t)],eq(t,0),[U],['hyp'],mp(le(l,i),'hyp',weaken(l,i,'hyp')))
 const step=intro(gen(z,intro(peel(nm,[r,i],term(S,r,i),l,z,U,V,via(add(U,V),'hyp',rw(U,0,ih,rw(V,0,apply(nm+'_term_before',[r,i,l,V]),'ring')))))))
 lemma(nm+'_prefix_before',[r,i],[],all(l,prop(l)),induct(l,base,step))
 for(const ei of [true,false]){
  const T=ei?S:1-S,tag=ei?'even':'odd',tm=altKey(T)
  // Binomial product identity after shifting j=i+k: C(r,j)C(j,i)=C(r,i)C(r-i,k).
  const jj=add(i,k), RawA=a,RawB=b,RawH=h,maskA=c,maskT=d
  const [p0,p1,p2,p3,p4,p5]=vars('c0 c1 c2 gap0 gap1 c3')
  const exactSub=readSub(jj,i,e,change(t=>Sub(jj,i,t),e,k,apply('add_sub_cancel_left',[i,k,e]),'hyp'))
  const chooseEq=invoke([p0,p1,p2,p3,p4,p5],[C(r,jj,p0),C(jj,i,p1),C(r,i,p2),Sub(r,i,p3),Sub(jj,i,p4),C(p3,p4,p5)],eq(mul(p0,p1),mul(p2,p5)),[RawA,RawB,H,g,k,RawH],['hyp','hyp','hyp','hyp',exactSub,'hyp'],apply('nat_choose_mul',[r,jj,i],[witness(k,'ring')]))
  // use fresh declared H at this scope
  function branch(ek){const chosen=(ei===ek)===(S===0),h1=plusParity(i,k,ei,ek);if(chosen)return via(mul(maskA,RawB),'hyp',mul(RawA,RawB),rw(maskA,RawA,sel(S,r,jj,maskA,RawA,h1),'ring'),mul(H,RawH),chooseEq,rw(RawH,t,sym(sel(T,g,k,t,RawH,'hyp')),'ring'));return via(mul(maskA,RawB),'hyp',0,rw(maskA,0,nosel(S,r,jj,maskA,RawA,h1),'ring'),rw(t,0,nosel(T,g,k,t,RawH,'hyp'),'ring'))}
  const tProof=openT(S,r,i,jj,z,maskA,RawB,openAlt(S,r,jj,maskA,RawA,openAlt(T,g,k,t,RawH,cases(eq(z,mul(H,t)),E(k),branch(true),branch(false)))))
  lemma(nm+'_shift_'+tag,[r,i,k,g,H,z,t],[parity(ei,i),Sub(r,i,g),C(r,i,H),KTerm(S,r,i,jj,z),AltTerm(T,g,k,t)],eq(z,mul(H,t)),tProof)
  const prop=L=>{const [X,Y]=vars('kernel prefix alt prefix');return every([X,Y],impl(KSum(S,r,i,add(i,L),X),AltSum(T,g,L,Y),eq(X,mul(H,Y))))}
  const prefixZero=invoke([t],[KSum(S,r,i,i,t)],eq(t,0),[X],[change(t=>KSum(S,r,i,t,X),add(i,0),i,'ring','hyp')],mp(le(i,i),spec(l,imp(le(l,i),all(t,imp(KSum(S,r,i,l,t),eq(t,0)))),i,use(nm+'_prefix_before',r,i)),refl(i)))
  const base=gens([X,Y],intros(2,via(0,prefixZero,rw(Y,0,apply(tm+'_zero',[g,Y]),'ring'))))
  const ih=invoke([U,V],[KSum(S,r,i,add(i,L),U),AltSum(T,g,L,V)],eq(U,mul(H,V)),[x,y])
  const eqLast=apply(nm+'_shift_'+tag,[r,i,L,g,H,a,b])
  const end=via(add(x,a),'hyp',add(mul(H,y),mul(H,b)),rw(x,mul(H,y),ih,rw(a,mul(H,b),eqLast,'ring')),mul(H,add(y,b)),'ring',rw(add(y,b),Y,sym(),'ring'))
  const nproof=change(t=>KSum(S,r,i,t,X),add(i,s(L)),s(add(i,L)),'ring','hyp')
  const step=gens([X,Y],intros(2,peel(nm,[r,i],term(S,r,i),add(i,L),X,x,a,peel(tm,[g],(i,z)=>AltTerm(T,g,i,z),L,Y,y,b,end),nproof)))
  lemma(nm+'_prefix_shift_'+tag,[r,i,g,H],[parity(ei,i),Sub(r,i,g),C(r,i,H)],all(L,prop(L)),induct(L,base,step))
 }
}
const shiftFull=(S,ei,X,U)=>{const T=ei?S:1-S,nm=key(S),tag=ei?'even':'odd';const [L,x,y]=vars('shift length x y');const premise=every([x,y],impl(KSum(S,r,i,add(i,L),x),AltSum(T,g,L,y),eq(x,mul(H,y))));const kk=v('replacement index');const lenEq=via(s(add(i,g)),congr(kk,s(kk),r,add(i,g),sym()),'ring');return invoke([x,y],[KSum(S,r,i,add(i,s(g)),x),AltSum(T,g,s(g),y)],eq(x,mul(H,y)),[X,U],[change(k=>KSum(S,r,i,k,X),s(r),add(i,s(g)),lenEq,'hyp'),'hyp'],spec(L,premise,s(g),apply(nm+'_prefix_shift_'+tag,[r,i,g,H])))}
const altEq=apply('faulhaber_alternating_binomial_zero',[k,U,V],[change(g=>AltSum(0,g,s(g),U),g,s(k),'hyp','hyp'),change(g=>AltSum(1,g,s(g),V),g,s(k),'hyp','hyp')])
const eCase=via(mul(H,U),shiftFull(0,true,X,U),mul(H,V),rw(U,V,altEq,'ring'),sym(shiftFull(1,true,Y,V)))
const oCase=via(mul(H,V),shiftFull(0,false,X,V),mul(H,U),rw(V,U,sym(altEq),'ring'),sym(shiftFull(1,false,Y,U)))
const fullEq=cases(eq(X,Y),E(i),eCase,oCase)
const fullBody=readSub(r,i,g,have(eq(add(i,g),r),subEq(r,i,g,weaken(i,r,'hyp')),gap(k,s(i),r,
 have(eq(g,s(k)),addCan(g,s(k),i,via(r,'hyp',add(s(i),k),sym(),'ring')),readChoose(r,i,H,obtain(U,AltSum(0,g,s(g),U),use('faulhaber_even_total',g,s(g)),obtain(V,AltSum(1,g,s(g),V),use('faulhaber_odd_total',g,s(g)),fullEq)))))))
lemma('faulhaber_kernel_full_cancel',[r,i,X,Y],[lt(i,r),KSum(0,r,i,s(r),X),KSum(1,r,i,s(r),Y)],eq(X,Y),fullBody)
for(const S of [0,1])for(const ei of [true,false]){
 const nm=key(S),tag=ei?'even':'odd',selected=ei===(S===0),lastVal=selected?H:0
 const raw=selected?via(a,sel(S,r,r,c,a,'hyp'),apply('nat_choose_self',[r,a])):nosel(S,r,r,c,a,'hyp')
 const ex=via(mul(c,b),'hyp',rw(c,selected?1:0,raw,rw(b,H,sameChoose(r,i,b,H),'ring')))
 lemma(nm+'_last_'+tag,[r,i,z,H],[parity(ei,r),C(r,i,H),KTerm(S,r,i,r,z)],eq(z,lastVal),openT(S,r,i,r,z,c,b,openAlt(S,r,r,c,a,ex)))
}
for(const ei of [true,false]){
 const tag=ei?'even':'odd',target=ei?eq(add(X,H),Y):eq(X,add(Y,H))
 const last0=apply('faulhaber_kernel_even_last_'+tag,[r,i,U,H]),last1=apply('faulhaber_kernel_odd_last_'+tag,[r,i,V,H])
 const sum0=apply('faulhaber_kernel_even_snoc',[r,i,r,X,U]),sum1=apply('faulhaber_kernel_odd_snoc',[r,i,r,Y,V])
 const eqfull=apply('faulhaber_kernel_full_cancel',[r,i,add(X,U),add(Y,V)],['hyp',sum0,sum1])
 const finish=ei?via(add(X,U),rw(H,U,sym(last0),'ring'),add(Y,V),eqfull,rw(V,0,last1,'ring')):via(add(X,U),rw(U,0,last0,'ring'),add(Y,V),eqfull,rw(V,H,last1,'ring'))
 lemma('faulhaber_kernel_truncated_'+tag,[r,i,H,X,Y],[lt(i,r),parity(ei,r),C(r,i,H),KSum(0,r,i,r,X),KSum(1,r,i,r,Y)],target,
 obtain(U,KTerm(0,r,i,r,U),apply('faulhaber_kernel_even_term_total',[r,i,r]),obtain(V,KTerm(1,r,i,r,V),apply('faulhaber_kernel_odd_term_total',[r,i,r]),finish)))
}
