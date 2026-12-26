import './siegel-radix-helpers.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../../tools/order.mjs';
import {entry} from '../../../tools/sequence.mjs';import {sub} from '../../../tools/graphs.mjs';
import {readEntry,sameEntry} from '../../../tools/entry.mjs';import {sum,summation,peel,uniqueSum} from '../../../tools/sums.mjs';
import {valid,readValid} from '../../../tools/tabulate.mjs';
export const coord=(pa,pb,n,i,j,z)=>entry(pa,pb,add(mul(i,n),j),z);
const termParts=(pa,pb,qa,qb,n,i,da,db,B,j,t,p,q,d,c)=>[coord(pa,pb,n,i,j,p),coord(qa,qb,n,i,j,q),entry(da,db,j,d),sub(B,d,c),eq(t,add(mul(p,d),mul(q,c)))];
export function rowTerm(pa,pb,qa,qb,n,i,da,db,B){return (j,t)=>{const [p,q,d,c]=vars('term positive negative digit complement');return exists([p,q,d,c],conj(...termParts(pa,pb,qa,qb,n,i,da,db,B,j,t,p,q,d,c)))}}
export const rowSum=(pa,pb,qa,qb,n,i,da,db,B,k,z)=>sum(rowTerm(pa,pb,qa,qb,n,i,da,db,B),k,z);
const [pa,pb,qa,qb,n,i,da,db,B,j,p,q,d,c,x,y,p2,q2,d2,c2,H,k,m]=vars('positive code stride negative code stride matrix width row digit code stride upper digit column positive negative digit complement first second positive2 negative2 digit2 complement2 matrix bound prefix len height');
const params=[pa,pb,qa,qb,n,i,da,db,B],T=rowTerm(...params),S=(k,z)=>sum(T,k,z);
function openTerm(j,t,p,q,d,c,body,proof='hyp'){const fs=termParts(...params,j,t,p,q,d,c);return obtainAll([p,q,d,c],conj(...fs),proof,unpack(fs,'hyp',body))}
const termTotalBody=k=>obtain(p,coord(pa,pb,n,i,k,p),readEntry(pa,pb,add(mul(i,n),k)),obtain(q,coord(qa,qb,n,i,k,q),readEntry(qa,qb,add(mul(i,n),k)),obtain(d,entry(da,db,k,d),readEntry(da,db,k),obtain(c,sub(B,d,c),use('sub_total',B,d),witness(add(mul(p,d),mul(q,c)),witnesses([p,q,d,c],pack('hyp','hyp','hyp','hyp','ring')))))));
lemma('siegel_row_term_total',[...params,j],[],ex(x,T(j,x)),termTotalBody(j));
const pEq=k=>sameEntry(pa,pb,add(mul(i,n),k),p,p2),qEq=k=>sameEntry(qa,qb,add(mul(i,n),k),q,q2),dEq=k=>sameEntry(da,db,k,d,d2);
const simplEq=rw(p,p2,'hyp',rw(q,q2,'hyp',rw(d,d2,'hyp',rw(c,c2,'hyp','ring'))));
const termEqual=(j,x,y)=>openTerm(j,x,p,q,d,c,openTerm(j,y,p2,q2,d2,c2,
 have(eq(p,p2),pEq(j),have(eq(q,q2),qEq(j),have(eq(d,d2),dEq(j),have(eq(c,c2),apply('sub_unique',[B,d,c,c2],['hyp',change(t=>sub(B,t,c2),d2,d,sym(),'hyp')]),via(add(mul(p,d),mul(q,c)),'hyp',add(mul(p2,d2),mul(q2,c2)),simplEq,sym())))))));
lemma('siegel_row_term_unique',[...params,j,x,y],[T(j,x),T(j,y)],eq(x,y),termEqual(j,x,y));
summation('siegel_row_sum',params,T,j=>use('siegel_row_term_total',...params,j),(j,x,y)=>apply('siegel_row_term_unique',[...params,j,x,y]));
export function matrixBound(pa,pb,qa,qb,m,n,H){const [i,j,p,q]=vars('matrix bounds row column positive negative');return every([i,j,p,q],impl(lt(i,m),lt(j,n),coord(pa,pb,n,i,j,p),coord(qa,qb,n,i,j,q),and(le(add(p,q),H),eq(mul(p,q),0))))}
export function matrixAt(pa,pb,qa,qb,m,n,H,i,j,p,q,hi,hj,hp,hq,g){const [a,b,c,d]=vars('matrix bounds row column positive negative');return invoke([a,b,c,d],[lt(a,m),lt(b,n),coord(pa,pb,n,a,b,c),coord(qa,qb,n,a,b,d)],and(le(add(c,d),H),eq(mul(c,d),0)),[i,j,p,q],[hi,hj,hp,hq],g)}
const digitOK=valid((_,d)=>lt(d,s(B)),da,db,n);
const pLe=trans(p,add(p,q),H,convert(p,add(p,q),add(p,0),add(p,q),plus(p,p,0,q,refl(p),zero(q))),'hyp');
const qLe=trans(q,add(p,q),H,convert(q,add(p,q),add(0,q),add(p,q),plus(0,p,q,q,zero(p),refl(q))),'hyp');
// An explicit equality for the saturated complement, under the digit bound.
const [complement]=vars('rewrite complement');const finalEq=via(mul(H,add(d,c)),'ring',congr(complement,mul(H,complement),add(d,c),B,'hyp'));
const termBoundClean=convert(x,mul(H,B),add(mul(p,d),mul(q,c)),add(mul(H,d),mul(H,c)),plus(mul(p,d),mul(H,d),mul(q,c),mul(H,c),times(p,H,d,d,pLe,refl(d)),times(q,H,c,c,qLe,refl(c))),'hyp',finalEq);
const boundTermBody=openTerm(j,x,p,q,d,c,unpack([le(add(p,q),H),eq(mul(p,q),0)],matrixAt(pa,pb,qa,qb,m,n,H,i,j,p,q,'hyp','hyp','hyp','hyp','hyp'),
 have(le(d,B),unsucc(d,B,readValid((_,d)=>lt(d,s(B)),da,db,n,j,d,'hyp','hyp','hyp')),have(eq(add(d,c),B),mp(le(d,B),left(imp(le(B,d),eq(c,0))),'hyp'),termBoundClean))));
lemma('siegel_row_term_bound',[...params,m,H,j,x],[matrixBound(pa,pb,qa,qb,m,n,H),lt(i,m),digitOK,lt(j,n),T(j,x)],le(x,mul(H,B)),boundTermBody);
const sumBoundForm=k=>every([x],impl(le(k,n),S(k,x),le(x,mul(k,mul(H,B)))));
const sumBase=change(t=>le(t,mul(0,mul(H,B))),0,x,sym(apply('siegel_row_sum_zero',[...params,x])),convert(0,mul(0,mul(H,B)),0,0,refl(0)));
const [xx]=vars('sum induction value');const sumIH=invoke([xx],[le(k,n),S(k,xx)],le(xx,mul(k,mul(H,B))),[x], [trans(k,s(k),n,use('le_succ',k),'hyp'),'hyp']);
const lastBound=apply('siegel_row_term_bound',[...params,m,H,k,y],['hyp','hyp','hyp','hyp','hyp']);
const sumSucc=peel('siegel_row_sum',params,T,k,c2,x,y,
 convert(c2,mul(s(k),mul(H,B)),add(x,y),add(mul(k,mul(H,B)),mul(H,B)),plus(x,mul(k,mul(H,B)),y,mul(H,B),sumIH,lastBound),'hyp','ring'));
lemma('siegel_row_sum_bound',[...params,m,H],[matrixBound(pa,pb,qa,qb,m,n,H),lt(i,m),digitOK],all(k,sumBoundForm(k)),induct(k,gen(x,intros(2,sumBase)),gen(c2,intros(2,sumSucc))));
