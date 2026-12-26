import '../../../tools/proofs.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request} from '../../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../../tools/order.mjs';
import {entry} from '../../../tools/sequence.mjs';import {power as P,remainder as R,quotient as Q} from '../../../tools/graphs.mjs';
import {appendCode,prefix,copyEntry} from '../../../tools/append.mjs';import {readEntry,sameEntry} from '../../../tools/entry.mjs';import {readBack,valid,readValid,tabulate,tabulated,realize,totalOn} from '../../../tools/tabulate.mjs';import {readPower,samePower} from '../../../tools/recursion.mjs';import {zeroPower,stepPower,peelPower} from '../../../tools/power.mjs';import {readQ,readR,remBound,identity} from '../../../tools/mod-order.mjs';import {openQ} from '../../../tools/division.mjs';

export function radixStep(b,n,da,db,ea,eb){const [i,d,u,w]=vars('radix step index digit prior next');return every([i,d,u,w],impl(lt(i,n),entry(da,db,i,d),entry(ea,eb,i,u),entry(ea,eb,s(i),w),and(lt(d,b),eq(w,add(mul(b,u),d)))))}
export const radixParts=(b,n,da,db,ea,eb,x)=>[entry(ea,eb,0,0),entry(ea,eb,n,x),radixStep(b,n,da,db,ea,eb)];
export const radix=(b,n,da,db,ea,eb,x)=>conj(...radixParts(b,n,da,db,ea,eb,x));
export function stepAt(b,n,da,db,ea,eb,i,d,u,w,hi,hd,hu,hw,proof='hyp'){const [j,t,y,z]=vars('radix j digit pre post');return invoke([j,t,y,z],[lt(j,n),entry(da,db,j,t),entry(ea,eb,j,y),entry(ea,eb,s(j),z)],and(lt(t,b),eq(z,add(mul(b,y),t))),[i,d,u,w],[hi,hd,hu,hw],proof)}
const [b,n,da,db,ea,eb,x,d0,y,ec,ed,dc,dd,i,d,u,w]=vars('radixBase radixLen digitCode digitStride prefCode prefStride value appendDigit newValue newPrefCode newPrefStride newDigitCode newDigitStride readIndex readDigit readPre readPost');
const oldParts=radixParts(b,n,da,db,ea,eb,x),oldRad=radix(b,n,da,db,ea,eb,x),nextRad=radix(b,s(n),da,db,ec,ed,y),newPrefix=prefix(ea,eb,ec,ed,s(n));
const hiOld=strict(i,n,unsucc(i,n));
const hiSuccOld=succLe(s(i),n,hiOld);
const oldStep=stepAt(b,n,da,db,ea,eb,i,d,u,w,hiOld,'hyp',readBack(ea,eb,ec,ed,s(n),i,u,'hyp','hyp','hyp'),readBack(ea,eb,ec,ed,s(n),s(i),w,'hyp',hiSuccOld,'hyp'));
const atDigit=change(t=>entry(da,db,t,d),i,n,'hyp','hyp');
const atOld=change(t=>entry(ec,ed,t,u),i,n,'hyp','hyp');
const atNew=change(t=>entry(ec,ed,s(t),w),i,n,'hyp','hyp');
const digitEq=sameEntry(da,db,n,d,d0,atDigit,'hyp');
const oldEq=sameEntry(ea,eb,n,u,x,readBack(ea,eb,ec,ed,s(n),n,u,'hyp',refl(s(n)),atOld),'hyp');
const newEq=sameEntry(ec,ed,s(n),w,y,atNew,'hyp');
const newBound=change(t=>lt(t,b),d0,d,sym(digitEq),'hyp');
const [priorRewrite,digitRewrite]=vars('priorRewrite digitRewrite');const newValue=via(y,newEq,add(mul(b,x),d0),'hyp',add(mul(b,u),d0),congr(priorRewrite,add(mul(b,priorRewrite),d0),x,u,sym(oldEq)),congr(digitRewrite,add(mul(b,u),digitRewrite),d0,d,sym(digitEq)));
const newStep=both(newBound,newValue);
const steps=gens([i,d,u,w],intros(4,cases(and(lt(d,b),eq(w,add(mul(b,u),d))),eq(i,n),newStep,oldStep)));
const extended=witnesses([ec,ed],pack(copyEntry(ea,eb,ec,ed,s(n),0,0,posSucc(n),'hyp','hyp'),'hyp',steps));
lemma('siegel_radix_extend',[b,n,da,db,ea,eb,x,d0,y],[oldRad,entry(da,db,n,d0),lt(d0,b),eq(y,add(mul(b,x),d0))],exists([ec,ed],nextRad),
 unpack(oldParts,'hyp',appendCode(ea,eb,s(n),y,ec,ed,extended)));
// Transport a radix prefix to an extended digit table, with the same prefix value table.
const relRad=radix(b,n,dc,dd,ea,eb,x);
const relSteps=gens([i,d,u,w],intros(4,stepAt(b,n,da,db,ea,eb,i,d,u,w,'hyp',readBack(da,db,dc,dd,n,i,d),'hyp','hyp')));
lemma('siegel_radix_relabel_digits',[b,n,da,db,dc,dd,ea,eb,x],[oldRad,prefix(da,db,dc,dd,n)],relRad,unpack(oldParts,'hyp',pack('hyp','hyp',relSteps)));
// Any prefix of a radix row gives a shorter numeral.
const nextOrig=radix(b,s(n),da,db,ea,eb,y);
const restrictSteps=gens([i,d,u,w],intros(4,stepAt(b,s(n),da,db,ea,eb,i,d,u,w,ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp','hyp','hyp')));
lemma('siegel_radix_restrict',[b,n,da,db,ea,eb,x,y],[nextOrig,entry(ea,eb,n,x)],oldRad,unpack(radixParts(b,s(n),da,db,ea,eb,y),'hyp',pack('hyp','hyp',restrictSteps)));
export const extendRadix=(b,n,da,db,ea,eb,x,d,y,p,q,r,t)=>apply('siegel_radix_extend',[b,n,da,db,ea,eb,x,d,y],[p,q,r,t]);
export const relabelRadix=(b,n,da,db,dc,dd,ea,eb,x,p,q)=>apply('siegel_radix_relabel_digits',[b,n,da,db,dc,dd,ea,eb,x],[p,q]);
export const restrictRadix=(b,n,da,db,ea,eb,x,y,p,q)=>apply('siegel_radix_restrict',[b,n,da,db,ea,eb,x,y],[p,q]);



// Encode any bounded digit table by simple radix prefix recurrence.
const zeroEntry=pack(posSucc(mul(s(0),0)),witness(0,'ring'));
function radixBase(b,da,db){return pack(zeroEntry,zeroEntry,gens([i,d,u,w],intros(4,absurd(conflict(i,0,'hyp',zero(i))))))}
const digitBound=(i,d)=>lt(d,b);
const boundedDigits=n=>valid(digitBound,da,db,n);
const encoded=n=>exists([ea,eb,x],radix(b,n,da,db,ea,eb,x));
const priorDigits=gens([i,d],intros(2,readValid(digitBound,da,db,s(n),i,d,ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp')));
const encBase=intro(witnesses([0,0,0],radixBase(b,da,db)));
const encStep=intro(obtainAll([ea,eb,x],oldRad,mp(boundedDigits(n),'hyp',priorDigits),
 obtain(d0,entry(da,db,n,d0),readEntry(da,db,n),have(lt(d0,b),readValid(digitBound,da,db,s(n),n,d0,refl(s(n)),'hyp'),
 obtainAll([ec,ed],radix(b,s(n),da,db,ec,ed,add(mul(b,x),d0)),extendRadix(b,n,da,db,ea,eb,x,d0,add(mul(b,x),d0),'hyp','hyp','hyp','ring'),witnesses([ec,ed,add(mul(b,x),d0)],'hyp'))))));
lemma('siegel_radix_encode_total',[b,da,db],[],all(n,imp(boundedDigits(n),encoded(n))),induct(n,encBase,encStep));
export const encodeRadix=(b,n,da,db,p)=>invoke([v('badBinder')],[],eq(0,0),[n],[],use('le_refl',0));
// Replace the dummy convenience wrapper with an explicit scoped application below.
export function encodeBounded(b,n,da,db,p){const [j,a,c,z]=vars('encode length code stride value');return invoke([j],[valid((i,d)=>lt(d,b),da,db,j)],exists([a,c,z],radix(b,j,da,db,a,c,z)),[n],[p],use('siegel_radix_encode_total',b,da,db))}

// The upper numeral at each recurrence step is below the next radix power.
const [p0,pnext]=vars('radix power prior power next');
const partial=convert(s(add(mul(b,u),d)),add(mul(b,u),b),s(add(d,mul(b,u))),add(b,mul(b,u)),plusLt(d,b,mul(b,u),mul(b,u),'hyp',refl(mul(b,u))));
const nextB=convert(add(mul(b,u),b),mul(p0,b),mul(s(u),b),mul(p0,b),times(s(u),p0,b,b,'hyp',refl(b)));
lemma('siegel_radix_step_bound',[b,p0,u,d],[lt(u,p0),lt(d,b)],lt(add(mul(b,u),d),mul(p0,b)),ltLe(add(mul(b,u),d),add(mul(b,u),b),mul(p0,b),partial,nextB));
const [bda,bdb,bea,beb,bx,bp]=vars('bound digits code stride prefix code stride numeral power');
const boundIH=invoke([bda,bdb,bea,beb,bx,bp],[radix(b,n,bda,bdb,bea,beb,bx),P(b,n,bp)],lt(bx,bp),[da,db,ea,eb,u,p0],[restrictRadix(b,n,da,db,ea,eb,u,x),'hyp']);
const boundEmpty=unpack(radixParts(b,0,da,db,ea,eb,x),'hyp',change(t=>lt(t,pnext),0,x,sym(sameEntry(ea,eb,0,x,0)),change(t=>lt(0,t),1,pnext,sym(zeroPower(b,pnext)),posSucc(0))));
const boundLast=have(lt(u,p0),boundIH,unpack([lt(d,b),eq(x,add(mul(b,u),d))],stepAt(b,s(n),da,db,ea,eb,n,d,u,x,refl(s(n)),'hyp','hyp','hyp'),
 change(t=>lt(t,pnext),add(mul(b,u),d),x,sym(),change(t=>lt(add(mul(b,u),d),t),mul(p0,b),pnext,sym(),apply('siegel_radix_step_bound',[b,p0,u,d])))));
const boundStep=unpack(radixParts(b,s(n),da,db,ea,eb,x),'hyp',peelPower(b,n,pnext,p0,obtain(u,entry(ea,eb,n,u),readEntry(ea,eb,n),obtain(d,entry(da,db,n,d),readEntry(da,db,n),boundLast))));
const boundForm=n=>every([da,db,ea,eb,x,pnext],impl(radix(b,n,da,db,ea,eb,x),P(b,n,pnext),lt(x,pnext)));
lemma('siegel_radix_bound',[b],[],all(n,boundForm(n)),induct(n,gens([da,db,ea,eb,x,pnext],intros(2,boundEmpty)),gens([da,db,ea,eb,x,pnext],intros(2,boundStep))));
export function radixBound(b,n,da,db,ea,eb,x,p,h,q){const [l,a,c,e,f,z,pw]=vars('bound len digits stride prefix stride numeral power');return invoke([l,a,c,e,f,z,pw],[radix(b,l,a,c,e,f,z),P(b,l,pw)],lt(z,pw),[n,da,db,ea,eb,x,p],[h,q],use('siegel_radix_bound',b))}

// Decode every numeral less than the radix power, by quotient/remainder
// and appending the last digit. The prefix length strictly decreases.
const decoded=(n,x)=>exists([da,db,ea,eb],radix(b,n,da,db,ea,eb,x));
const [q0,r0]=vars('decoded quotient decoded remainder');
const decodeForm=n=>every([pnext,x],impl(P(b,n,pnext),lt(x,pnext),decoded(n,x)));
const emptyX=eqLE(x,0,unsucc(x,0,change(t=>lt(x,t),pnext,1,zeroPower(b,pnext),'hyp')),zero(x));
const decodeBase=have(eq(x,0),emptyX,witnesses([0,0,0,0],change(t=>radix(b,0,0,0,0,0,t),0,x,sym(),radixBase(b,0,0))));
const qLt=notLe(p0,q0,intro(conflict(x,mul(p0,b),change(t=>lt(x,t),pnext,mul(p0,b),'hyp','hyp'),
 trans(mul(p0,b),mul(q0,b),x,times(p0,q0,b,b,'hyp',refl(b)),convert(mul(q0,b),x,add(mul(b,q0),0),add(mul(b,q0),r0),plus(mul(b,q0),mul(b,q0),0,r0,refl(mul(b,q0)),zero(r0)),'ring','hyp')))));
const [dp,dx]=vars('decode power decode numeral');
const decodeIH=invoke([dp,dx],[P(b,n,dp),lt(dx,dp)],decoded(n,dx),[p0,q0],['hyp',qLt]);
const decodeAppend=appendCode(da,db,n,r0,dc,dd,
 obtainAll([ec,ed],radix(b,s(n),dc,dd,ec,ed,x),extendRadix(b,n,dc,dd,ea,eb,q0,r0,x,
 relabelRadix(b,n,da,db,dc,dd,ea,eb,q0,'hyp','hyp'),'hyp','hyp',sym()),witnesses([dc,dd,ec,ed],'hyp')));
const decodeStep=peelPower(b,n,pnext,p0,readQ(x,b,q0,openQ(x,b,q0,r0,obtainAll([da,db,ea,eb],radix(b,n,da,db,ea,eb,q0),decodeIH,decodeAppend),'hyp')));
lemma('siegel_radix_decode_total',[b],[lt(0,b)],all(n,decodeForm(n)),induct(n,gens([pnext,x],intros(2,decodeBase)),gens([pnext,x],intros(2,decodeStep))));

// Agreement of all represented digit entries, independent of arbitrary beta strides.
export function digitAgreement(n,da,db,dc,dd){const [j,a,c]=vars('digit agreement index first second');return every([j,a,c],impl(lt(j,n),entry(da,db,j,a),entry(dc,dd,j,c),eq(a,c)))}
export function agreeAt(n,da,db,dc,dd,i,d,e,h,p,q,g){const [j,a,c]=vars('digit agreement index first second');return invoke([j,a,c],[lt(j,n),entry(da,db,j,a),entry(dc,dd,j,c)],eq(a,c),[i,d,e],[h,p,q],g)}
const [fa,fb,z,e,jj,aa,cc]=vars('second prefix second stride second value second digit generic index first entry second entry');
const secondRad=(l,t)=>radix(b,l,dc,dd,fa,fb,t);
const firstRad=(l,t)=>radix(b,l,da,db,ea,eb,t);
const agreeForm=l=>every([da,db,dc,dd,ea,eb,fa,fb,x,z],impl(firstRad(l,x),secondRad(l,z),digitAgreement(l,da,db,dc,dd),eq(x,z)));
const [a1,a2,a3,a4,a5,a6,a7,a8,x1,z1]=vars('first digit code stride second code stride first prefix stride second prefix stride first value second value');
const agreeEarlier=gens([jj,aa,cc],intros(3,agreeAt(s(n),da,db,dc,dd,jj,aa,cc,ltLe(jj,n,s(n),'hyp',use('le_succ',n)),'hyp','hyp','hyp')));
const samePrior=invoke([a1,a2,a3,a4,a5,a6,a7,a8,x1,z1],[radix(b,n,a1,a2,a5,a6,x1),radix(b,n,a3,a4,a7,a8,z1),digitAgreement(n,a1,a2,a3,a4)],eq(x1,z1),[da,db,dc,dd,ea,eb,fa,fb,u,w],[restrictRadix(b,n,da,db,ea,eb,u,x,'hyp','hyp'),restrictRadix(b,n,dc,dd,fa,fb,w,z,'hyp','hyp'),agreeEarlier]);
const digitLastEq=agreeAt(s(n),da,db,dc,dd,n,d,e,refl(s(n)),'hyp','hyp','hyp');
const xStep=stepAt(b,s(n),da,db,ea,eb,n,d,u,x,refl(s(n)),'hyp','hyp','hyp');
const zStep=stepAt(b,s(n),dc,dd,fa,fb,n,e,w,z,refl(s(n)),'hyp','hyp','hyp');
const algebraEq=via(add(mul(b,w),d),congr(priorRewrite,add(mul(b,priorRewrite),d),u,w,'hyp'),congr(digitRewrite,add(mul(b,w),digitRewrite),d,e,'hyp'));
const valLast=have(eq(u,w),samePrior,have(eq(d,e),digitLastEq,
 unpack([lt(d,b),eq(x,add(mul(b,u),d))],xStep,unpack([lt(e,b),eq(z,add(mul(b,w),e))],zStep,
 via(add(mul(b,u),d),'hyp',add(mul(b,w),e),algebraEq,sym())))));
function openLast(body){return unpack(radixParts(b,s(n),da,db,ea,eb,x),'hyp',unpack(radixParts(b,s(n),dc,dd,fa,fb,z),'hyp',
 obtain(u,entry(ea,eb,n,u),readEntry(ea,eb,n),obtain(w,entry(fa,fb,n,w),readEntry(fa,fb,n),obtain(d,entry(da,db,n,d),readEntry(da,db,n),obtain(e,entry(dc,dd,n,e),readEntry(dc,dd,n),body))))))}
const sameEmpty=unpack(radixParts(b,0,da,db,ea,eb,x),'hyp',unpack(radixParts(b,0,dc,dd,fa,fb,z),'hyp',via(0,sameEntry(ea,eb,0,x,0),sym(sameEntry(fa,fb,0,z,0)))));
lemma('siegel_radix_same_value',[b],[],all(n,agreeForm(n)),induct(n,gens([da,db,dc,dd,ea,eb,fa,fb,x,z],intros(3,sameEmpty)),gens([da,db,dc,dd,ea,eb,fa,fb,x,z],intros(3,openLast(valLast)))));
export function sameRadixValue(b,n,da,db,dc,dd,ea,eb,fa,fb,x,z,p,q,g){const [j,a,c,d,e,f,h,k,l,v,w]=vars('len dcode dstride ccode cstride ecode estride fcode fstride value target');return invoke([j,a,c,d,e,f,h,k,l,v,w],[radix(b,j,a,c,f,h,v),radix(b,j,d,e,k,l,w),digitAgreement(j,a,c,d,e)],eq(v,w),[n,da,db,dc,dd,ea,eb,fa,fb,x,z],[p,q,g],use('siegel_radix_same_value',b))}

// Equal numerals force all digits equal. Euclidean quotient and remainder uniqueness
// handles the final radix position, then induction handles the earlier positions.
const sameDigitsForm=l=>every([da,db,dc,dd,ea,eb,fa,fb,x,z],impl(firstRad(l,x),secondRad(l,z),eq(x,z),digitAgreement(l,da,db,dc,dd)));
const sameEarlier=invoke([a1,a2,a3,a4,a5,a6,a7,a8,x1,z1],[radix(b,n,a1,a2,a5,a6,x1),radix(b,n,a3,a4,a7,a8,z1),eq(x1,z1)],digitAgreement(n,a1,a2,a3,a4),[da,db,dc,dd,ea,eb,fa,fb,u,w],[restrictRadix(b,n,da,db,ea,eb,u,x,'hyp','hyp'),restrictRadix(b,n,dc,dd,fa,fb,w,z,'hyp','hyp'),'hyp']);
const lastDivEq=apply('division_unique',[x,b,u,d,w,e],[both('hyp',sym()),both('hyp',via(z,sym(),sym()))]);
const lastAgree=via(d,sameEntry(da,db,n,aa,d,change(v=>entry(da,db,v,aa),jj,n,'hyp','hyp'),'hyp'),e,'hyp',sym(sameEntry(dc,dd,n,cc,e,change(v=>entry(dc,dd,v,cc),jj,n,'hyp','hyp'),'hyp')));
const earlierAgree=agreeAt(n,da,db,dc,dd,jj,aa,cc,strict(jj,n,unsucc(jj,n)),'hyp','hyp',sameEarlier);
const digitConsequence=gens([jj,aa,cc],intros(3,cases(eq(aa,cc),eq(jj,n),lastAgree,earlierAgree)));
const digitsLast=unpack([lt(d,b),eq(x,add(mul(b,u),d))],xStep,unpack([lt(e,b),eq(z,add(mul(b,w),e))],zStep,unpack([eq(u,w),eq(d,e)],lastDivEq,digitConsequence)));
const digitEmpty=gens([jj,aa,cc],intros(3,absurd(conflict(jj,0,'hyp',zero(jj)))));
lemma('siegel_radix_same_digits',[b],[],all(n,sameDigitsForm(n)),induct(n,gens([da,db,dc,dd,ea,eb,fa,fb,x,z],intros(3,digitEmpty)),gens([da,db,dc,dd,ea,eb,fa,fb,x,z],intros(3,openLast(digitsLast)))));
export function sameRadixDigits(b,n,da,db,dc,dd,ea,eb,fa,fb,x,z,p,q,g){const [j,a,c,d,e,f,h,k,l,v,w]=vars('len dcode dstride ccode cstride ecode estride fcode fstride value target');return invoke([j,a,c,d,e,f,h,k,l,v,w],[radix(b,j,a,c,f,h,v),radix(b,j,d,e,k,l,w),eq(v,w)],digitAgreement(j,a,c,d,e),[n,da,db,dc,dd,ea,eb,fa,fb,x,z],[p,q,g],use('siegel_radix_same_digits',b))}
// Use explicit conjunction elimination rather than a guessed association.
const digitsBoundedClean=unpack(radixParts(b,n,da,db,ea,eb,x),'hyp',gens([i,d],intros(2,obtain(u,entry(ea,eb,i,u),readEntry(ea,eb,i),obtain(w,entry(ea,eb,s(i),w),readEntry(ea,eb,s(i)),left(eq(w,add(mul(b,u),d)),stepAt(b,n,da,db,ea,eb,i,d,u,w,'hyp','hyp','hyp','hyp')))))));
lemma('siegel_radix_digits_bounded',[b,n,da,db,ea,eb,x],[radix(b,n,da,db,ea,eb,x)],valid((_,d)=>lt(d,b),da,db,n),digitsBoundedClean);
export function decodedRadix(b,n,p,x,h,q,r){const [j,z,w,a,c,e,f]=vars('decodeLen power value dcode dstride ecode estride');return invoke([j,z,w],[P(b,j,z),lt(w,z)],exists([a,c,e,f],radix(b,j,a,c,e,f,w)),[n,p,x],[q,r],apply('siegel_radix_decode_total',[b],[h]))}
