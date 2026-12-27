import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {choose as C,even as E} from '../tools/graphs.mjs'
import {readChoose,stepChoose} from '../tools/pascal.mjs'
import {sameChoose,firstChoose,outside} from '../tools/choose.mjs'
import {forward,reverse} from '../tools/divisibility.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
const [n,i,k,z,x,y,w,a,b,c,X,Y,Z,U,V,W,p,q,r,t]=vars('n i k z x y w a b c X Y Z U V W p q r t')
const side=(side,i)=>side===0?E(i):neg(E(i))
export const AltTerm=(side,n,i,z)=>{const a=v('choose');return ex(a,conj(C(n,i,a),imp(side===0?E(i):neg(E(i)),eq(z,a)),imp(side===0?neg(E(i)):E(i),eq(z,0))))}
const parts=(side,n,i,z,a)=>[C(n,i,a),imp(side===0?E(i):neg(E(i)),eq(z,a)),imp(side===0?neg(E(i)):E(i),eq(z,0))]
const openT=(S,n,i,z,a,body,proof='hyp')=>obtain(a,conj(...parts(S,n,i,z,a)),proof,unpack(parts(S,n,i,z,a),'hyp',body))
const term=(S,n)=>(i,z)=>AltTerm(S,n,i,z)
const key=S=>S===0?'faulhaber_even':'faulhaber_odd'
const selected=(S,n,i,z,a,h)=>mp(S===0?E(i):neg(E(i)),'hyp',h)
const notSelected=(S,n,i,z,a,h)=>mp(S===0?neg(E(i)):E(i),'hyp',h)
const eSucc=i=>change(t=>E(t),add(i,1),s(i),'ring',reverse(E(add(i,1)),neg(E(i)),use('nat_even_add_one',i)))
const neSucc=i=>intro(mp(E(i),forward(E(add(i,1)),neg(E(i)),use('nat_even_add_one',i),change(t=>E(t),s(i),add(i,1),'ring','hyp')),'hyp'))
for(const S of [0,1]){
 const nm=key(S),select=conj(...parts(S,n,i,z,a))
 const good=witnesses([a,a],pack('hyp',intro('rfl'),intro(absurd(mp(E(i),'hyp')))))
 const bad=witnesses([0,a],pack('hyp',intro(absurd(mp(E(i),'hyp'))),intro('rfl')))
 lemma(nm+'_term_total',[n,i],[],ex(z,AltTerm(S,n,i,z)),readChoose(n,i,a,cases(ex(z,AltTerm(S,n,i,z)),E(i),S===0?good:bad,S===0?bad:good)))
 const uq=via(a,selected(S,n,i,z,a,'hyp'),b,sameChoose(n,i,a,b),sym(selected(S,n,i,x,b,'hyp')))
 const uq0=via(0,notSelected(S,n,i,z,a,'hyp'),sym(notSelected(S,n,i,x,b,'hyp')))
 lemma(nm+'_term_unique',[n,i,z,x],[AltTerm(S,n,i,z),AltTerm(S,n,i,x)],eq(z,x),openT(S,n,i,z,a,openT(S,n,i,x,b,cases(eq(z,x),E(i),S===0?uq:uq0,S===0?uq0:uq))))
 summation(nm,[n],term(S,n),i=>apply(nm+'_term_total',[n,i]),(i,z,x)=>apply(nm+'_term_unique',[n,i,z,x]))
 const base0=S===0?via(a,selected(S,n,0,z,a,witness(0,'ring')),firstChoose(n,a)):notSelected(S,n,0,z,a,witness(0,'ring'))
 lemma(nm+'_term_zero',[n,z],[AltTerm(S,n,0,z)],eq(z,S===0?1:0),openT(S,n,0,z,a,base0))
 const outSel=via(a,selected(S,n,i,z,a,'hyp'),outside(n,i,a))
 const outNo=notSelected(S,n,i,z,a,'hyp')
 lemma(nm+'_term_outside',[n,i,z],[lt(n,i),AltTerm(S,n,i,z)],eq(z,0),openT(S,n,i,z,a,cases(eq(z,0),E(i),S===0?outSel:outNo,S===0?outNo:outSel)))
 const other=1-S
 // Pascal at successor index. The parity class of k+1 is opposite that of k.
 const goodCase=via(a,selected(S,s(n),s(i),z,a,S===0?eSucc(i):neSucc(i)),add(b,c),via(add(c,b),stepChoose(n,i,a,c,b),'ring'),rw(b,x,sym(selected(S,n,s(i),x,b,S===0?eSucc(i):neSucc(i))),rw(c,y,sym(selected(other,n,i,y,c,'hyp')),'ring')))
 const badCase=via(0,notSelected(S,s(n),s(i),z,a,S===0?neSucc(i):eSucc(i)),rw(x,0,notSelected(S,n,s(i),x,b,S===0?neSucc(i):eSucc(i)),rw(y,0,notSelected(other,n,i,y,c,'hyp'),'ring')))
 lemma(nm+'_term_pascal',[n,i,z,x,y],[AltTerm(S,s(n),s(i),z),AltTerm(S,n,s(i),x),AltTerm(other,n,i,y)],eq(z,add(x,y)),openT(S,s(n),s(i),z,a,openT(S,n,s(i),x,b,openT(other,n,i,y,c,cases(eq(z,add(x,y)),E(i),S===0?badCase:goodCase,S===0?goodCase:badCase)))))
}
export const AltSum=(S,n,k,z)=>sum(term(S,n),k,z)
for(const S of [0,1]){
 const nm=key(S),other=1-S,om=key(other),zeroVal=S===0?1:0
 const baseSum=(n,z)=>peel(nm,[n],term(S,n),0,z,U,V,via(add(U,V),'hyp',rw(U,0,apply(nm+'_zero',[n,U]),rw(V,zeroVal,apply(nm+'_term_zero',[n,V]),'ring'))))
 lemma(nm+'_one',[n,z],[AltSum(S,n,1,z)],eq(z,zeroVal),baseSum(n,z))
 const prop=k=>{const [X,Y,Z]=vars('prefix X Y Z');return every([X,Y,Z],impl(AltSum(S,s(n),s(k),X),AltSum(S,n,s(k),Y),AltSum(other,n,k,Z),eq(X,add(Y,Z))))}
 const base=gens([X,Y,Z],intros(3,via(zeroVal,apply(nm+'_one',[s(n),X]),rw(Y,zeroVal,apply(nm+'_one',[n,Y]),rw(Z,0,apply(om+'_zero',[n,Z]),'ring')))))
 const [jx,jy,jz]=vars('ih x ih y ih z');const ih=invoke([jx,jy,jz],[AltSum(S,s(n),s(k),jx),AltSum(S,n,s(k),jy),AltSum(other,n,k,jz)],eq(jx,add(jy,jz)),[U,V,W])
 const last=apply(nm+'_term_pascal',[n,k,p,q,r])
 const e=via(add(U,p),'hyp',add(add(V,W),add(q,r)),rw(U,add(V,W),ih,rw(p,add(q,r),last,'ring')),add(add(V,q),add(W,r)),'ring',rw(add(V,q),Y,sym(),rw(add(W,r),Z,sym(),'ring')))
 const step=gens([X,Y,Z],intros(3,peel(nm,[s(n)],term(S,s(n)),s(k),X,U,p,peel(nm,[n],term(S,n),s(k),Y,V,q,peel(om,[n],term(other,n),k,Z,W,r,e)))))
 lemma(nm+'_prefix_pascal',[n],[],all(k,prop(k)),induct(k,base,step))
}
const ext=(S,n,X,x)=>{const nm=key(S);return obtain(x,AltTerm(S,n,s(n),x),apply(nm+'_term_total',[n,s(n)]),have(eq(x,0),apply(nm+'_term_outside',[n,s(n),x],[refl(s(n)),'hyp']),change(t=>AltSum(S,n,s(s(n)),t),add(X,x),X,rw(x,0,'hyp','ring'),apply(nm+'_snoc',[n,s(n),X,x]))))}
const pas=(S,n,X,Y,Z)=>{const nm=key(S),[k,u,v,w]=vars('k u v w');return invoke([u,v,w],[AltSum(S,s(n),s(s(n)),u),AltSum(S,n,s(s(n)),v),AltSum(1-S,n,s(n),w)],eq(u,add(v,w)),[X,Y,Z],['hyp','hyp','hyp'],spec(k,every([u,v,w],impl(AltSum(S,s(n),s(k),u),AltSum(S,n,s(k),v),AltSum(1-S,n,k,w),eq(u,add(v,w)))),s(n),use(nm+'_prefix_pascal',n)))}
const res=via(add(U,V),pas(0,n,X,U,V),add(V,U),'ring',sym(pas(1,n,Y,V,U)))
lemma('faulhaber_alternating_binomial_zero',[n,X,Y],[AltSum(0,s(n),s(s(n)),X),AltSum(1,s(n),s(s(n)),Y)],eq(X,Y),
 obtain(U,AltSum(0,n,s(n),U),use('faulhaber_even_total',n,s(n)),obtain(V,AltSum(1,n,s(n),V),use('faulhaber_odd_total',n,s(n)),have(AltSum(0,n,s(s(n)),U),ext(0,n,U,x),have(AltSum(1,n,s(s(n)),V),ext(1,n,V,y),res)))))
