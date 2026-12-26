import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {factorial as F,choose as C} from '../tools/graphs.mjs'
import {readFact} from '../tools/recursion.mjs'
import {chooseProd} from '../tools/choose.mjs'
import {factPos} from '../tools/fact.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
const [i,j,k,m,a,b,c,d,f,g,h,I,J,T]=vars('i j k m a b c d f g h fi fj fk')
const A=mul(a,b),B=mul(c,d),K=mul(mul(I,J),T)
const c1=chooseProd(m,i,a,add(j,k),f,I,g,'hyp','hyp','hyp','hyp','hyp')
const c2=chooseProd(add(j,k),j,b,k,g,J,T,'hyp','ring','hyp','hyp','hyp')
const c3=chooseProd(m,j,c,add(i,k),f,J,h,'hyp',via(add(i,add(j,k)),'ring','hyp'),'hyp','hyp','hyp')
const c4=chooseProd(add(i,k),i,d,k,h,I,T,'hyp','ring','hyp','hyp','hyp')
const route1=via(mul(mul(I,mul(mul(J,T),b)),a),'ring',mul(mul(I,g),a),rw(mul(mul(J,T),b),g,c2,'ring'),c1)
const route2=via(mul(mul(J,mul(mul(I,T),d)),c),'ring',mul(mul(J,h),c),rw(mul(mul(I,T),d),h,c4,'ring'),c3)
const equality=via(f,route1,sym(route2))
const p=posMul(mul(I,J),T,posMul(I,J,factPos(i,I),factPos(j,J)),factPos(k,T))
const proof=mulCancel(A,B,K,equality,intro(mp(eq(0,K),ne(0,K,p),sym())))
lemma('faulhaber_choose_interchange',[i,j,k,m,a,b,c,d],[eq(add(i,add(j,k)),m),C(m,i,a),C(add(j,k),j,b),C(m,j,c),C(add(i,k),i,d)],eq(A,B),
 readFact(m,f,readFact(add(j,k),g,readFact(add(i,k),h,readFact(i,I,readFact(j,J,readFact(k,T,proof)))))))
