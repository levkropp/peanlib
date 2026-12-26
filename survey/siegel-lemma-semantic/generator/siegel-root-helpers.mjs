import './siegel-row-helpers.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../../tools/order.mjs';
import {power as P} from '../../../tools/graphs.mjs';import {readPower,samePower} from '../../../tools/recursion.mjs';import {zeroPower,onePower,stepPower,peelPower,monoPow,sumPower} from '../../../tools/power.mjs';import {powPos} from '../../../tools/fact.mjs';
export function rootParts(d,T,B,l,h){return [P(B,d,l),P(s(B),d,h),le(l,T),lt(T,h)]}
export function rootGraph(d,T,B){const [l,h]=vars('lower and upper integer powers');return exists([l,h],conj(...rootParts(d,T,B,l,h)))}
const [d,T,B,l,h,k,u,w,j,a,b,x,y,m,n,C,pC,pB,pS,pU,pV,pN]=vars('positive exponent threshold root low high search index prior next pred base second value other rows cols size row exponent power radix rows power radix gaps power output power input power');
const rootTarget=ex(B,rootGraph(d,T,B));
const zeroBad=obtain(j,eq(d,s(j)),prev(d,intro(mp(eq(0,d),ne(0,d),sym()))),have(eq(w,0),apply('power_zero_base',[j,w],[change(t=>P(0,t,w),d,s(j),'hyp','hyp')]),absurd(conflict(T,w,'hyp',change(t=>le(t,T),0,w,sym(),zero(T))))));
const rootAt=k=>every([w],impl(P(k,d,w),lt(T,w),rootTarget));
const [v0]=vars('search prior power value');const rootIH=invoke([v0],[P(k,d,v0),lt(T,v0)],rootTarget,[u],['hyp','hyp']);
const rootStep=readPower(k,d,u,cases(rootTarget,le(u,T),witness(k,witnesses([u,w],pack('hyp','hyp','hyp','hyp'))),have(lt(T,u),notLe(u,T,'hyp'),rootIH)));
lemma('siegel_root_search',[d,T],[lt(0,d)],all(k,rootAt(k)),induct(k,gen(w,intros(2,zeroBad)),gen(w,intros(2,rootStep))));
const searchAt=invoke([k,w],[P(k,d,w),lt(T,w)],rootTarget,[s(T),h],['hyp',ltLe(T,s(T),h,refl(s(T)),monoPow(s(T),1,d,s(T),h,posSucc(T),'hyp',onePower(s(T)),'hyp'))],apply('siegel_root_search',[d,T]));
lemma('siegel_integer_root_total',[d,T],[lt(0,d)],rootTarget,readPower(s(T),d,h,searchAt));
export function powerBaseMono(a,b,n,x,y,p,q,r){const [k,l,h]=vars('power mono exponent values');return invoke([k,l,h],[P(a,k,l),P(b,k,h)],le(l,h),[n,x,y],[q,r],apply('power_mono_base',[a,b],[p]))}
export function powerBaseMul(a,b,n,x,y,p,q){const [k,l,h]=vars('power mult exponent values');return invoke([k,l,h],[P(a,k,l),P(b,k,h)],P(mul(a,b),k,mul(l,h)),[n,x,y],[p,q],use('power_mul_bases',a,b))}
// Exact counting inequality with n=m+d: (C*B+1)^m < (B+1)^n.
const outBase=s(mul(C,B)),radix=s(B),bigBase=mul(C,radix);
const underlyingLe=convert(outBase,bigBase,add(mul(C,B),1),add(mul(C,B),C),plus(mul(C,B),mul(C,B),1,C,refl(mul(C,B)),'hyp'));
const outPowerLe=powerBaseMono(outBase,bigBase,m,pU,mul(pC,pB),underlyingLe,'hyp',powerBaseMul(C,radix,m,pC,pB,'hyp','hyp'));
const radixPos=powPos(radix,m,pB,posSucc(B));
const prodBound=convert(s(mul(pC,pB)),mul(pB,pS),s(mul(pC,pB)),mul(pS,pB),timesLt(pC,pS,pB,pB,'hyp',radixPos,refl(pB)));
const inputPowerEq=samePower(radix,n,mul(pB,pS),pN,change(t=>P(radix,t,mul(pB,pS)),add(m,d),n,'hyp',sumPower(radix,m,d,pB,pS,'hyp','hyp')),'hyp');
lemma('siegel_counting_inequality',[C,B,m,n,d,pC,pB,pS,pU,pN],[le(1,C),eq(add(m,d),n),P(C,m,pC),P(radix,m,pB),P(radix,d,pS),P(outBase,m,pU),P(radix,n,pN),lt(pC,pS)],lt(pU,pN),
 leLt(pU,mul(pC,pB),pN,outPowerLe,change(t=>lt(mul(pC,pB),t),mul(pB,pS),pN,inputPowerEq,prodBound)));
