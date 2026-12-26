import '../tools/proofs.mjs'
import {entries,request} from '../tools/calculus.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
const val=(i,x,y)=>mul(s(i),add(x,y))
const F=(n,z)=>{const [a,b,i,x,y]=vars('dc ds di dx dy');return exists([a,b],conj(E(a,b,0,1),E(a,b,1,0),every([i,x,y],impl(lt(s(i),n),E(a,b,i,x),E(a,b,s(i),y),E(a,b,s(s(i)),val(i,x,y)))),E(a,b,n,z)))}
import {cells,either,divides as dvd} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {pos,iff,forward,reverse,contradict} from '../tools/divisibility.mjs'
import {subEq,subZero} from '../tools/truncated.mjs'

// Extend the beta table at i+2 from the two preceding entries.
// The same code always contains both 0 and 1, even when n = 0.
const [a,b,c,d,n,x,y,z,u,w,i,j,k,p,q,r,t,h,l,m]=vars(
  'code stride newCode newStride n left right result u w i j k p q r t h l m')
const S=cells(a,b),T=cells(c,d)
const next=(S,i,u,w)=>S(s(s(i)),val(i,u,w))
const pairs=(S,n)=>every([i,u,w],impl(lt(s(i),n),S(i,u),S(s(i),w),next(S,i,u,w)))
const fs=(S,n,z)=>[S(0,1),S(1,0),pairs(S,n),S(n,z)]
const open=(n,z,d,f='hyp')=>obtainAll([a,b],conj(...fs(S,n,z)),f,unpack(fs(S,n,z),'hyp',d))
const applyAt=(n,i,u,w,g,e,f)=>invoke([j,p,q],
  [lt(s(j),n),S(j,p),S(s(j),q)],next(S,j,p,q),[i,u,w],[g,e,f])
const prefix=(n,z,lim,e)=>witnesses([a,b],pack('hyp','hyp',gens([i,u,w],
  intros(3,applyAt(lim,i,u,w,ltLe(s(i),n,lim,'hyp',e)))),'hyp'))
const read=(n,x,d)=>obtain(x,S(n,x),readEntry(a,b,n),d)
const cell0=both(witness(0),witness(1)),cell1=both(witness(2),witness(1))
const base=(n,end,leq)=>witnesses([3,1],pack(cell0,cell1,
  gens([i,u,w],intros(3,absurd(conflict(s(i),n,'hyp',leq)))),end))
lemma('derange_start_zero',[],[],F(0,1),base(0,cell0,zero(s(i))))
lemma('derange_start_one',[],[],F(1,0),base(1,cell1,posSucc(i)))
lemma('nat_derange_zero',[z],[F(0,z)],eq(z,1),open(0,z,sameEntry(a,b,0,z,1)))
lemma('nat_derange_one',[z],[F(1,z)],eq(z,0),open(1,z,sameEntry(a,b,1,z,0)))
export const derangeZero=(z,h)=>apply('nat_derange_zero',[z],[h])
export const derangeOne=(z,h)=>apply('nat_derange_one',[z],[h])

const one=s(n),two=s(one)
const copy=(i,v,p,h)=>copyEntry(a,b,c,d,two,i,v,p,h)
const up=use('le_succ',n)
const atOld=ltLe(n,one,two,refl(one),use('le_succ',one))
const first=sameEntry(c,d,n,x,u,copy(n,x,atOld),change(t=>T(t,u),i,n,'hyp','hyp'))
const second=sameEntry(c,d,one,y,w,copy(one,y,refl(two)),change(t=>T(s(t),w),i,n,'hyp','hyp'))
const last=change(t=>next(T,t,u,w),n,i,sym(),change(t=>next(T,n,t,w),x,u,first,
  change(t=>next(T,n,x,t),y,w,second,'hyp')))
const onOld=readBack(a,b,c,d,two,i,u,'hyp',weaken(s(i),two))
const onNext=readBack(a,b,c,d,two,s(i),w)
const oldIndex=succLe(s(i),n,strict(i,n,unsucc(i,n,unsucc(s(i),one))))
const old=have(lt(s(i),one),oldIndex,copy(s(s(i)),val(i,u,w),succLe(s(s(i)),one),
  applyAt(one,i,u,w,'hyp',onOld,onNext)))
const extended=gens([i,u,w],intros(3,cases(next(T,i,u,w),eq(i,n),last,old)))
const table=witnesses([c,d],pack(copy(0,1,posSucc(one)),copy(1,0,succLe(1,one,posSucc(n))),extended,'hyp'))
const advance=witness(x,both(prefix(n,x,one,up),appendCode(a,b,two,val(n,x,y),c,d,table)))
lemma('derange_extend',[n,y],[F(one,y)],ex(x,and(F(n,x),F(two,val(n,x,y)))),
  open(one,y,read(n,x,advance)))
const firstStep=obtain(y,F(one,y),'hyp',obtain(x,and(F(n,x),F(two,val(n,x,y))),
  apply('derange_extend',[n,y]),witness(val(n,x,y),right(F(n,x)))))
lemma('derange_positive_total',[],[],all(n,ex(z,F(one,z))),
  induct(n,witness(0,use('derange_start_one')),firstStep))
lemma('derange_total',[],[],all(n,ex(z,F(n,z))),
  induct(n,witness(1,use('derange_start_zero')),use('derange_positive_total',n)))
export const readFib=(n,x,d)=>obtain(x,F(n,x),use('derange_total',n),d)

const peelParts=(n,z,x,y)=>[F(n,x),F(s(n),y),eq(z,val(n,x,y))]
const lastPair=sameEntry(a,b,two,z,val(n,x,y),'hyp',applyAt(two,n,x,y,refl(two)))
const getPair=read(n,x,read(one,y,witnesses([x,y],pack(prefix(n,x,two,weaken(n,two,atOld)),
  prefix(one,y,two,use('le_succ',one)),lastPair))))
lemma('derange_peel',[n,z],[F(two,z)],exists([x,y],conj(...peelParts(n,z,x,y))),open(two,z,getPair))
export const peelFib=(n,z,x,y,d,h)=>obtainAll([x,y],conj(...peelParts(n,z,x,y)),
  apply('derange_peel',[n,z],[h]),unpack(peelParts(n,z,x,y),'hyp',d))

const single=n=>every([k,h],impl(F(n,k),F(n,h),eq(k,h)))
const uniq=d=>gens([l,m],intros(2,d))
const index=invoke([p,q],[F(n,p),F(n,q)],eq(p,q),[x,u],[],left(single(one)))
const later=invoke([p,q],[F(one,p),F(one,q)],eq(p,q),[y,w],[],right(single(n)))
const bothSame=via(val(n,x,y),'hyp',val(n,u,w),rw(x,u,index,rw(y,w,later)),sym())
const after=uniq(peelFib(n,l,x,y,peelFib(n,m,u,w,bothSame)))
lemma('derange_unique_pair',[],[],all(n,and(single(n),single(one))),
  induct(n,both(uniq(via(1,derangeZero(l),sym(derangeZero(m)))),uniq(via(0,derangeOne(l),sym(derangeOne(m))))),
    both(right(single(n)),after)))
lemma('derange_unique',[n],[],single(n),left(single(one),use('derange_unique_pair',n)))
export const sameFib=(n,x,y,d,e)=>ap(use('derange_unique',n,x,y),[F(n,x),d],[F(n,y),e])
const extend=apply('derange_extend',[n,y])
const nextVal=change(t=>F(two,val(n,t,y)),u,x,sameFib(n,u,x,left(F(two,val(n,u,y)))),right(F(n,u)))
lemma('derange_step',[n,x,y],[F(n,x),F(one,y)],F(two,val(n,x,y)),
  obtain(u,and(F(n,u),F(two,val(n,u,y))),extend,nextVal))
export const derangeStep=(n,x,y,p,q)=>apply('derange_step',[n,x,y],[p,q])
lemma('derange_at_step',[n,x,y,z],[F(n,x),F(one,y),F(two,z)],eq(z,val(n,x,y)),
  sameFib(two,z,val(n,x,y),'hyp',derangeStep(n,x,y)))
export const derangeSum=(n,x,y,z,h,p,d)=>apply('derange_at_step',[n,x,y,z],[h,p,d])
export const setFib=(n,m,x,e,h='hyp')=>change(t=>F(t,x),n,m,e,h)
export const derangeValue=(n,x,y,e,h='hyp')=>change(t=>F(n,t),x,y,e,h)


const A=(n)=>{const [x,y]=vars('evenLeft evenRight');return every([x,y],impl(F(n,x),F(s(n),y),eq(mul(s(n),x),s(y))))}
const B=(n)=>{const [x,y]=vars('oddLeft oddRight');return every([x,y],impl(F(n,x),F(s(n),y),eq(y,s(mul(s(n),x)))))}
const av=(n,x,y,h,p,a)=>invoke([l,m],[F(n,l),F(s(n),m)],eq(mul(s(n),l),s(m)),[x,y],[h,p],a)
const bv=(n,x,y,h,p,b)=>invoke([l,m],[F(n,l),F(s(n),m)],eq(m,s(mul(s(n),l))),[x,y],[h,p],b)
const stepEQ=derangeSum(n,x,y,z,'hyp','hyp','hyp')
const evenEq=av(n,x,y,'hyp','hyp','hyp')
const oddEq=bv(n,x,y,'hyp','hyp','hyp')
const toOdd=via(val(n,x,y),stepEQ,add(mul(s(n),x),mul(s(n),y)),'ring',add(s(y),mul(s(n),y)),rw(mul(s(n),x),s(y),evenEq),'ring')
lemma('derange_even_to_odd',[n,y,z],[A(n),F(s(n),y),F(s(s(n)),z)],eq(z,s(mul(s(s(n)),y))),readFib(n,x,toOdd))
const toEven=sym(via(s(val(n,x,y)),rw(z,val(n,x,y),stepEQ),add(s(mul(s(n),x)),mul(s(n),y)),'ring',add(y,mul(s(n),y)),rw(s(mul(s(n),x)),y,sym(oddEq)),'ring'))
lemma('derange_odd_to_even',[n,y,z],[B(n),F(s(n),y),F(s(s(n)),z)],eq(mul(s(s(n)),y),s(z)),readFib(n,x,toEven))
const eToO=(n,p)=>{const [y,z]=vars('toOddY toOddZ');return gens([y,z],intros(2,apply('derange_even_to_odd',[n,y,z],[p])))}
const oToE=(n,p)=>{const [y,z]=vars('toEvenY toEvenZ');return gens([y,z],intros(2,apply('derange_odd_to_even',[n,y,z],[p])))}
const baseA=gens([l,m],intros(2,rw(l,1,derangeZero(l),rw(m,0,derangeOne(m),'ring'))))
const pairAt=(k)=>and(A(mul(2,k)),B(s(mul(2,k))))
const stepEven=change(t=>A(t),s(s(mul(2,k))),mul(2,s(k)),'ring',oToE(s(mul(2,k)),right(A(mul(2,k)))))
const stepOdd=eToO(mul(2,s(k)),stepEven)
lemma('derange_parity_pair',[],[],all(k,pairAt(k)),induct(k,both(change(t=>A(t),0,mul(2,0),'ring',baseA),eToO(mul(2,0),change(t=>A(t),0,mul(2,0),'ring',baseA))),both(stepEven,stepOdd)))

import {ascFactorial as Asc,even as Ev} from '../tools/graphs.mjs'
import {readAsc,sameAsc} from '../tools/ordered-selections.mjs'
import {stepA,atA} from '../tools/ascending.mjs'
import {addCan} from '../tools/divisibility.mjs'
function sumLane(key,active){
const [n,L,i,r,t,x,y,z,u,w,a,b,c,d,aa,bb,ii,jj,xx,yy,vv,rr,ss]=vars('row prefix column rem otherRem coeff nextCoeff end accumulator otherAccumulator code stride nextCode nextStride oldCode oldStride instI instJ instX instY instCoeff remValue otherRemValue')
const R=(n,i,z)=>{const[r,x]=vars('weightRemaining weightValue');return exists([r,x],conj(eq(add(i,r),n),Asc(s(i),r,x),and(imp(active(i),eq(z,x)),imp(neg(active(i)),eq(z,0)))))}
const openR=(n,i,z,r,x,p,body)=>obtainAll([r,x],conj(eq(add(i,r),n),Asc(s(i),r,x),and(imp(active(i),eq(z,x)),imp(neg(active(i)),eq(z,0)))),p,unpack([eq(add(i,r),n),Asc(s(i),r,x),and(imp(active(i),eq(z,x)),imp(neg(active(i)),eq(z,0)))],'hyp',body))
const atYes=(i,x,z)=>mp(active(i),left(imp(neg(active(i)),eq(z,0))))
const atNo=(i,x,z)=>mp(neg(active(i)),right(imp(active(i),eq(z,x))))
const make=(n,i,r,x,z,nz)=>witnesses([r,x],pack('hyp','hyp',nz))
const yesBuild=witness(x,make(n,i,r,x,x,both(intro('rfl'),intro(absurd(mp(active(i),'hyp'))))))
const noBuild=witness(0,make(n,i,r,x,0,both(intro(absurd(mp(active(i),'hyp'))),intro('rfl'))))
lemma(key+'_term_total',[n,i],[le(i,n)],ex(z,R(n,i,z)),obtain(r,eq(add(i,r),n),'hyp',readAsc(s(i),r,x,cases(ex(z,R(n,i,z)),active(i),yesBuild,noBuild))))
const rEq=addCan(r,t,i,via(n,'hyp',sym()))
const xyEq=sameAsc(s(i),r,x,y,'hyp',atA(s(i),t,r,y,sym(rEq),'hyp'))
const uniqueYes=via(x,atYes(i,x,z),y,xyEq,sym(atYes(i,y,w)))
const uniqueNo=via(0,atNo(i,x,z),sym(atNo(i,y,w)))
lemma(key+'_term_unique',[n,i,z,w],[R(n,i,z),R(n,i,w)],eq(z,w),openR(n,i,z,r,x,'hyp',openR(n,i,w,t,y,'hyp',cases(eq(z,w),active(i),uniqueYes,uniqueNo))))
const rNext=addCan(s(r),t,i,via(s(n),change(q=>eq(q,s(n)),s(add(i,r)),add(i,s(r)),'ring',congr(vv,s(vv),add(i,r),n,'hyp')),sym()))
const scaled=via(mul(add(s(i),r),x),stepA(s(i),r,y,x,atA(s(i),t,s(r),y,sym(rNext),'hyp') ,'hyp'),rw(add(s(i),r),s(n),via(s(add(i,r)),'ring',congr(vv,s(vv),add(i,r),n,'hyp'))))
const scaleYes=via(y,atYes(i,y,w),mul(s(n),x),scaled,rw(x,z,sym(atYes(i,x,z))))
const scaleNo=via(0,atNo(i,y,w),rw(z,0,atNo(i,x,z),'ring'))
lemma(key+'_term_scale',[n,i,z,w],[R(n,i,z),R(s(n),i,w)],eq(w,mul(s(n),z)),openR(n,i,z,r,x,'hyp',openR(s(n),i,w,t,y,'hyp',cases(eq(w,mul(s(n),z)),active(i),scaleYes,scaleNo))))
const rZero=addCan(r,0,n,via(n,'hyp','ring'))
const coeffOne=apply('nat_asc_factorial_zero',[s(n),x],[atA(s(n),r,0,x,rZero,'hyp')])
const diag=and(imp(active(n),eq(z,1)),imp(neg(active(n)),eq(z,0)))
lemma(key+'_term_diag',[n,z],[R(n,n,z)],diag,openR(n,n,z,r,x,'hyp',both(intro(via(x,atYes(n,x,z),coeffOne)),intro(atNo(n,x,z)))))
const rule=(n,a,b,L)=>{const [i,x,v]=vars('sumI sumX sumV');return every([i,x,v],impl(lt(i,L),E(a,b,i,x),R(n,i,v),E(a,b,s(i),add(x,v))))}
const Sum=(n,L,z)=>{const[a,b]=vars('sumCode sumStride');return exists([a,b],conj(E(a,b,0,0),rule(n,a,b,L),E(a,b,L,z)))}
const openS=(n,L,z,a,b,p,body)=>obtainAll([a,b],conj(E(a,b,0,0),rule(n,a,b,L),E(a,b,L,z)),p,unpack([E(a,b,0,0),rule(n,a,b,L),E(a,b,L,z)],'hyp',body))
const at=(n,a,b,L,i,x,v,hs=[],p='hyp')=>{const [j,y,w]=vars('instI instX instV');return invoke([j,y,w],[lt(j,L),E(a,b,j,y),R(n,j,w)],E(a,b,s(j),add(y,w)),[i,x,v],hs,p)}
const base=both(witness(0),witness(0))
lemma(key+'_sum_zero',[n],[],Sum(n,0,0),witnesses([0,0],pack(base,gens([i,u,vv],intros(3,absurd(conflict(i,0,'hyp',zero(i))))),base)))
const freshX=sameEntry(c,d,L,z,u,copyEntry(a,b,c,d,s(L),L,z,refl(s(L))),change(t=>E(c,d,t,u),i,L,'hyp','hyp'))
const freshV=apply(key+'_term_unique',[n,L,x,vv],['hyp',change(t=>R(n,t,vv),i,L,'hyp','hyp')])
const last=change(t=>E(c,d,s(t),add(u,vv)),L,i,sym(),change(t=>E(c,d,s(L),add(t,vv)),z,u,freshX,change(t=>E(c,d,s(L),add(z,t)),x,vv,freshV,'hyp')))
const old=have(lt(i,L),strict(i,L,unsucc(i,L)),copyEntry(a,b,c,d,s(L),s(i),add(u,vv),succLe(s(i),L),at(n,a,b,L,i,u,vv,['hyp',readBack(a,b,c,d,s(L),i,u),'hyp'])))
const ext=gens([i,u,vv],intros(3,cases(E(c,d,s(i),add(u,vv)),eq(i,L),last,old)))
lemma(key+'_sum_step',[n,L,z,x],[Sum(n,L,z),R(n,L,x)],Sum(n,s(L),add(z,x)),openS(n,L,z,a,b,'hyp',appendCode(a,b,s(L),add(z,x),c,d,witnesses([c,d],pack(copyEntry(a,b,c,d,s(L),0,0,posSucc(L)),ext,'hyp')))))
const totalProp=L=>imp(le(L,s(n)),ex(z,Sum(n,L,z)))
const totalStep=intro(obtain(z,Sum(n,L,z),mp(le(L,s(n)),'hyp',weaken(L,s(n))),obtain(x,R(n,L,x),apply(key+'_term_total',[n,L],[unsucc(L,n)]),witness(add(z,x),apply(key+'_sum_step',[n,L,z,x])))))
lemma(key+'_sum_total',[n],[],all(L,totalProp(L)),induct(L,intro(witness(0,use(key+'_sum_zero',n))),totalStep))
const prefix=gens([i,u,vv],intros(3,at(n,a,b,s(L),i,u,vv,[ltLe(i,L,s(L),'hyp',use('le_succ',L))])))
const peelResult=and(Sum(n,L,x),and(R(n,L,y),eq(z,add(x,y))))
lemma(key+'_sum_peel',[n,L,z],[le(L,n),Sum(n,s(L),z)],exists([x,y],peelResult),openS(n,s(L),z,a,b,'hyp',
obtain(x,E(a,b,L,x),readEntry(a,b,L),obtain(y,R(n,L,y),apply(key+'_term_total',[n,L]),witnesses([x,y],pack(witnesses([a,b],pack('hyp',prefix,'hyp')),'hyp',sameEntry(a,b,s(L),z,add(x,y),'hyp',at(n,a,b,s(L),L,x,y,[refl(s(L))]))))))))
const peel=(n,L,z,x,y,p,body)=>obtainAll([x,y],and(Sum(n,L,x),and(R(n,L,y),eq(z,add(x,y)))),apply(key+'_sum_peel',[n,L,z],['hyp',p]),unpack([Sum(n,L,x),R(n,L,y),eq(z,add(x,y))],'hyp',body))
const scaleProp=L=>imp(le(L,s(n)),every([z,w],impl(Sum(n,L,z),Sum(s(n),L,w),eq(w,mul(s(n),z)))))
const sumAtZero=(n,z)=>openS(n,0,z,a,b,'hyp',sameEntry(a,b,0,z,0))
const scaleBase=intro(gens([z,w],intros(2,via(0,sumAtZero(s(n),w),rw(z,0,sumAtZero(n,z))))))
const hypScale=invoke([xx,yy],[Sum(n,L,xx),Sum(s(n),L,yy)],eq(yy,mul(s(n),xx)),[x,u],['hyp','hyp'],mp(le(L,s(n)),'hyp',weaken(L,s(n))))
const scaleDone=via(add(u,vv),'hyp',add(mul(s(n),x),mul(s(n),y)),rw(u,mul(s(n),x),hypScale,rw(vv,mul(s(n),y),apply(key+'_term_scale',[n,L,y,vv]))),mul(s(n),add(x,y)),'ring',rw(add(x,y),z,sym()))
const scaleNext=intro(gens([z,w],intros(2,have(le(L,n),unsucc(L,n),have(le(L,s(n)),weaken(L,s(n)),peel(n,L,z,x,y,'hyp',peel(s(n),L,w,u,vv,'hyp',scaleDone)))))))
lemma(key+'_sum_scale',[n],[],all(L,scaleProp(L)),induct(L,scaleBase,scaleNext))
return {R,Sum,peel,sumAtZero}
}
const posLane=sumLane('der_pos',i=>Ev(i))
const negLane=sumLane('der_neg',i=>neg(Ev(i)))

import {odd as O} from '../tools/graphs.mjs'
const oddEv=(n)=>forward(neg(Ev(n)),O(n),use('nat_not_even_iff_odd',n))
{
const [n,k,d,e,l,m]=vars('n parityD parityE k d e')
const evenEq=via(add(k,k),'hyp','ring')
const oddEq=via(add(mul(2,k),1),'hyp','ring')
const E1=eq(mul(s(n),d),s(e)),E2=eq(e,s(mul(s(n),d)))
const evenProof=invoke([l,m],[F(mul(2,k),l),F(s(mul(2,k)),m)],eq(mul(s(mul(2,k)),l),s(m)),[d,e],[change(t=>F(t,d),n,mul(2,k),evenEq,'hyp'),change(t=>F(s(t),e),n,mul(2,k),evenEq,'hyp')],left(B(s(mul(2,k))),use('derange_parity_pair',k)))
const oddIdx=s(mul(2,k)),oddProof=invoke([l,m],[F(oddIdx,l),F(s(oddIdx),m)],eq(m,s(mul(s(oddIdx),l))),[d,e],[change(t=>F(t,d),n,oddIdx,oddEq,'hyp'),change(t=>F(s(t),e),n,oddIdx,oddEq,'hyp')],right(A(mul(2,k)),use('derange_parity_pair',k)))
lemma('derange_even_signed',[n,d,e],[Ev(n),F(n,d),F(s(n),e)],E1,obtain(k,eq(n,add(k,k)),'hyp',change(t=>eq(mul(s(t),d),s(e)),mul(2,k),n,sym(evenEq),evenProof)))
lemma('derange_odd_signed',[n,d,e],[neg(Ev(n)),F(n,d),F(s(n),e)],E2,obtain(k,eq(n,add(mul(2,k),1)),oddEv(n),change(t=>eq(e,s(mul(s(t),d))),oddIdx,n,sym(oddEq),oddProof)))
}
{
const P=posLane.Sum,Q=negLane.Sum
const posR=posLane.R,negR=negLane.R
const [N,D,Pv,Qv,p0,p1,q0,q1,d,p,q,k,xx,yy,zz]=vars('N derangeVal posVal negVal posPre posTerm negPre negTerm oldD oldP oldQ k instD instP instQ')
const balance=N=>every([D,Pv,Qv],impl(F(N,D),P(N,s(N),Pv),Q(N,s(N),Qv),eq(Pv,add(D,Qv))))
const even0=witness(0,'ring'),notNotEven0=intro(mp(Ev(0),'hyp',even0))
const posD=mp(Ev(0),left(imp(neg(Ev(0)),eq(p1,0)),apply('der_pos_term_diag',[0,p1])),even0)
const negD=mp(neg(neg(Ev(0))),right(imp(neg(Ev(0)),eq(q1,1)),apply('der_neg_term_diag',[0,q1])),notNotEven0)
const baseEq=rw(Pv,add(p0,p1),'hyp',rw(Qv,add(q0,q1),'hyp',rw(p0,0,posLane.sumAtZero(0,p0),rw(q0,0,negLane.sumAtZero(0,q0),rw(p1,1,posD,rw(q1,0,negD,rw(D,1,derangeZero(D),'ring')))))))
const base=gens([D,Pv,Qv],intros(3,have(le(0,0),refl(0),posLane.peel(0,0,Pv,p0,p1,'hyp',negLane.peel(0,0,Qv,q0,q1,'hyp',baseEq)))))
const oldBal=invoke([xx,yy,zz],[F(N,xx),P(N,s(N),yy),Q(N,s(N),zz)],eq(yy,add(xx,zz)),[d,p,q])
const sc=(key,S,n,l,u,v)=>{const [a,b]=vars('oldTotal newTotal');return invoke([a,b],[S(n,l,a),S(s(n),l,b)],eq(b,mul(s(n),a)),[u,v],[],mp(le(l,s(n)),use(key,n,l),refl(s(n))))}
const posScale=sc('der_pos_sum_scale',P,N,s(N),p,p0),negScale=sc('der_neg_sum_scale',Q,N,s(N),q,q0)
const flip=use('nat_even_add_one',N)
const noEvenNext=intro(mp(Ev(N),forward(Ev(s(N)),neg(Ev(N)),change(t=>iff(Ev(t),neg(Ev(N))),add(N,1),s(N),'ring',flip)),'hyp'))
const evenNext=reverse(Ev(s(N)),neg(Ev(N)),change(t=>iff(Ev(t),neg(Ev(N))),add(N,1),s(N),'ring',flip))
const noNotEvenNext=intro(mp(Ev(s(N)),'hyp',evenNext))
const posZero=mp(neg(Ev(s(N))),right(imp(Ev(s(N)),eq(p1,1)),apply('der_pos_term_diag',[s(N),p1])),noEvenNext)
const negOne=mp(neg(Ev(s(N))),left(imp(neg(neg(Ev(s(N)))),eq(q1,0)),apply('der_neg_term_diag',[s(N),q1])),noEvenNext)
const posOne=mp(Ev(s(N)),left(imp(neg(Ev(s(N))),eq(p1,0)),apply('der_pos_term_diag',[s(N),p1])),evenNext)
const negZero=mp(neg(neg(Ev(s(N)))),right(imp(neg(Ev(s(N))),eq(q1,1)),apply('der_neg_term_diag',[s(N),q1])),noNotEvenNext)
const evenFinish=rw(Pv,add(p0,p1),'hyp',rw(Qv,add(q0,q1),'hyp',rw(p0,mul(s(N),p),posScale,rw(q0,mul(s(N),q),negScale,rw(p1,0,posZero,rw(q1,1,negOne,rw(p,add(d,q),oldBal,via(add(mul(s(N),d),mul(s(N),q)),'ring',rw(mul(s(N),d),s(D),apply('derange_even_signed',[N,d,D]))))))))))
const oddFinish=rw(Pv,add(p0,p1),'hyp',rw(Qv,add(q0,q1),'hyp',rw(p0,mul(s(N),p),posScale,rw(q0,mul(s(N),q),negScale,rw(p1,1,posOne,rw(q1,0,negZero,rw(p,add(d,q),oldBal,rw(D,s(mul(s(N),d)),apply('derange_odd_signed',[N,d,D])))))))))
const advance=gens([D,Pv,Qv],intros(3,have(le(s(N),s(N)),refl(s(N)),posLane.peel(s(N),s(N),Pv,p0,p1,'hyp',negLane.peel(s(N),s(N),Qv,q0,q1,'hyp',readFib(N,d,
obtain(p,P(N,s(N),p),mp(le(s(N),s(N)),use('der_pos_sum_total',N,s(N)),refl(s(N))),obtain(q,Q(N,s(N),q),mp(le(s(N),s(N)),use('der_neg_sum_total',N,s(N)),refl(s(N))),cases(eq(Pv,add(D,Qv)),Ev(N),evenFinish,oddFinish)))))))))
lemma('derange_weighted_balance',[],[],all(N,balance(N)),induct(N,base,advance))
}
const ids=['beta_append','factorial_total','derange_total','derange_weighted_balance']
const full=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_derange_weighted_balance';lemma(bundle,[],[],conj(...ids.map(full)),pack(...ids.map(id=>use(id))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='derange_weighted_balance_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path})=>({reason,path}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
