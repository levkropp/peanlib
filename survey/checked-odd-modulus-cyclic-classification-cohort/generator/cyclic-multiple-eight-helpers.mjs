import '../tools/proofs.mjs'
import './cyclic-crt-involution-helpers.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,cancelMulLt,times,trans,notLt,opposite,prev,posPred} from '../tools/order.mjs'
import {power as P,modEq as M} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
const [t,g,h,A,B,D,x,e,z,m]=vars('offset generator inverse first second third unit exponent pow modulus')
const p=mul(8,s(t)),aa=add(mul(4,t),5),bb=add(mul(8,t),7),dd=add(mul(4,t),3);
const U=(m,x,y)=>conj(lt(x,m),lt(y,m),M(m,mul(x,y),1));
const I=(m,x)=>and(U(m,x,x),neg(M(m,x,1)));
const triple=(p)=>exists([A,B,D],conj(I(p,A),I(p,B),I(p,D),neg(M(p,A,B)),neg(M(p,A,D)),neg(M(p,B,D))));
const nc=(m,g,h)=>ex(x,and(U(m,x,x),every([e,z],and(impl(P(g,e,z),M(m,z,x),'bot'),impl(P(h,e,z),M(m,z,x),'bot')))))
const al=witness(add(mul(4,t),2),'ring'),bl=witness(0,'ring'),dl=witness(add(mul(4,t),4),'ring');
const oneL=witness(add(mul(8,t),6),'ring');
const negMod=(a,b,al,bl,neAB)=>intro(mp(eq(a,b),neAB,apply('nat_mod_eq_eq_of_lt_of_lt',[p,a,b],['hyp',al,bl])));
const neqLt=(a,b,k)=>ne(a,b,witness(k,'ring'));
const revNe=(a,b,k)=>intro(mp(eq(b,a),neqLt(b,a,k),sym()));
const nA=negMod(aa,1,al,oneL,revNe(aa,1,add(mul(4,t),3)));
const nB=negMod(bb,1,bl,oneL,revNe(bb,1,add(mul(8,t),5)));
const nD=negMod(dd,1,dl,oneL,revNe(dd,1,add(mul(4,t),1)));
const ab=negMod(aa,bb,al,bl,neqLt(aa,bb,add(mul(4,t),1)));
const ad=negMod(aa,dd,al,dl,revNe(aa,dd,1));
const bd=negMod(bb,dd,bl,dl,revNe(bb,dd,add(mul(4,t),3)));
const aSq=witnesses([0,add(mul(2,t),3)],'ring'),bSq=change(q=>M(q,mul(bb,bb),1),s(bb),p,'ring',apply('cyclic_neg_one_square',[bb],[witness(add(mul(8,t),6),'ring')])),dSq=witnesses([0,add(mul(2,t),1)],'ring');
const tr=witnesses([aa,bb,dd],pack(both(pack(al,al,aSq),nA),both(pack(bl,bl,bSq),nB),both(pack(dl,dl,dSq),nD),ab,ad,bd))
lemma('cyclic_multiple_eight_three',[t],[],triple(p),tr)
const toMul1=change(q=>triple(q),p,mul(p,1),'ring',use('cyclic_multiple_eight_three',t))
const toUnit1=change(q=>U(q,g,h),p,mul(p,1),'ring','hyp')
const mulPos=change(q=>lt(0,q),p,mul(p,1),'ring',posMul(8,s(t),witness(7,'ring'),posSucc(t)))
const bad=change(q=>nc(q,g,h),mul(p,1),p,'ring',apply('cyclic_three_involution_obstruction',[p,1,g,h],[mulPos,toMul1,toUnit1]))
lemma('scope_cyclic_multiple_eight_obstruction',[t,g,h],[U(p,g,h)],nc(p,g,h),bad)
