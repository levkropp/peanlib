import './sigma-traces.mjs'
import {once,parts,trace,readTrace,stepAt,POrd,POdd,ordR,oddR,Sum,OddSum,Sigma,OddSigma,stepYes,stepNo,formula,finish} from './sigma-traces.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P,even as Ev,odd as Od,coprime as Cop} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul} from '../../tools/order.mjs'
import {pos,dvdLE,forward,reverse,iff} from '../../tools/divisibility.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {cancelCoprime,dividesMul,scaleDvd,unscaleDvd} from '../../tools/scaling.mjs'
import {noOdd} from '../../tools/odd.mjs'
const [n,m,d,l,i,x,y,z,a,b,c,e,f,g,X,Y,Z,oldX,oldY,oldZ,midX,midZ,k,t,u,v,w]=vars('n m divisor L idx x y z a b c e f g X Y Z oldX oldY oldZ midX midZ k t u v w')
const twoN=mul(2,n),oddDivisor=Od(d)
lemma('scope_euler_odd_dvd_double',[n,d],[Od(d)],iff(dvd(d,twoN),dvd(d,n)),both(
 intro(cancelCoprime(d,n,2,change(q=>dvd(d,q),twoN,mul(n,2),'ring','hyp'),reverse(Cop(d,2),Od(d),use('nat_coprime_two_right',d)))),
 intro(dividesMul(d,2,n))))
// Generic exact comparison of two different divisor contribution predicates,
// instantiated here with proved equivalence at every natural index.
function compare(id,params,hs,PrA,PrB,hitAB,hitBA,RA,RB,G1,G2){
 const [a,b,c,d,L,v,w,i,x,y,oa,ob,X,Y]=vars('codeA strideA codeB strideB length outA outB i x y priorA priorB X Y')
 const at=i=>{const [x,y]=vars('left right');return every([x,y],impl(le(i,L),E(a,b,i,x),E(c,d,i,y),eq(x,y)))}
 const base=gens([X,Y],intros(3,via(0,sameEntry(a,b,0,X,0),sym(sameEntry(c,d,0,Y,0)))))
 const ih=invoke([x,y],[le(i,L),E(a,b,i,x),E(c,d,i,y)],eq(x,y),[oa,ob],[weaken(i,L),'hyp','hyp'])
 const r1=stepAt(RA,a,b,L,i,oa,X),r2=stepAt(RB,c,d,L,i,ob,Y)
 const h2=hitAB(i,'hyp'),not2=intro(mp(PrA(i),'hyp',hitBA(i,'hyp')))
 const yes=via(add(oa,s(i)),stepYes(PrA,i,oa,X,r1),add(ob,s(i)),congr(t,add(t,s(i)),oa,ob,ih),sym(stepYes(PrB,i,ob,Y,r2,h2)))
 const no=via(oa,stepNo(PrA,i,oa,X,r1),ob,ih,sym(stepNo(PrB,i,ob,Y,r2,not2)))
 const adv=gens([X,Y],intros(3,obtain(oa,E(a,b,i,oa),readEntry(a,b,i),obtain(ob,E(c,d,i,ob),readEntry(c,d,i),cases(eq(X,Y),PrA(i),yes,no)))))
 const end=invoke([x,y],[le(L,L),E(a,b,L,x),E(c,d,L,y)],eq(x,y),[v,w],[refl(L),'hyp','hyp'],spec(i,at(i),L,induct(i,base,adv)))
 lemma(id,[...params,L,v,w],[...hs,G1(L,v),G2(L,w)],eq(v,w),readTrace(RA,L,v,a,b,readTrace(RB,L,w,c,d,end)))
}
const oddDvd=(i,p)=>forward(dvd(s(i),twoN),dvd(s(i),n),apply('scope_euler_odd_dvd_double',[n,s(i)],[right(dvd(s(i),twoN),p)]),left(Od(s(i)),p))
const oddHitForward=(i,p)=>both(oddDvd(i,p),right(dvd(s(i),twoN),p))
const oddHitBackward=(i,p)=>both(reverse(dvd(s(i),twoN),dvd(s(i),n),apply('scope_euler_odd_dvd_double',[n,s(i)],[right(dvd(s(i),n),p)]),left(Od(s(i)),p)),right(dvd(s(i),n),p))
compare('scope_euler_odd_double_prefix',[n],[],POdd(twoN),POdd(n),oddHitForward,oddHitBackward,oddR(twoN),oddR(n),(L,x)=>OddSum(twoN,L,x),(L,x)=>OddSum(n,L,x))
compare('scope_euler_sum_odd_number',[n],[Od(n)],POrd(n),POdd(n),(i,p)=>both(p,apply('odd_of_dvd_nat',[s(i),n],['hyp',p])),(i,p)=>left(Od(s(i)),p),ordR(n),oddR(n),(L,x)=>Sum(n,L,x),(L,x)=>OddSum(n,L,x))
// No divisor of a positive n beyond n can contribute to its finite sum.
// Tail extension: the odd sum of a positive n agrees at every prefix ≥n.
// At index n+k, the contribution predicate is false by its divisor bound.
const off=k=>add(n,k),at=k=>OddSum(n,off(k),x)
const outside2=intro(conflict(off(k),n,dvdLE(s(off(k)),n,left(Od(s(off(k)))),'hyp'),witness(k,'rfl')))
const tailStep=both(intro(absurd(mp(POdd(n)(off(k)),outside2))),intro('rfl'))
const tailBase=change(t=>OddSum(n,t,x),n,off(0),sym(use('add_zero',n)),'hyp')
const tailSucc=change(t=>OddSum(n,t,x),s(off(k)),off(s(k)),'ring',apply('scope_euler_odd_sigma_step',[n,off(k),x,x],['hyp',tailStep]))
lemma('scope_euler_odd_tail',[n,x],[neg(eq(n,0)),OddSigma(n,x)],all(k,at(k)),induct(k,tailBase,tailSucc))
// use theorem with its two explicit hypotheses before instantiating offset
const doubleTailCorrect=change(t=>OddSum(n,t,x),off(n),twoN,'ring',spec(k,at(k),n,apply('scope_euler_odd_tail',[n,x])))
lemma('scope_euler_odd_sigma_double',[n,x,y],[neg(eq(n,0)),OddSigma(n,x),OddSigma(twoN,y)],eq(y,x),apply('scope_euler_odd_double_prefix',[n,twoN,y,x],['hyp',doubleTailCorrect]))
// Pair recurrence: ordinary sum on 2n, its odd part, and ordinary sum
// on n. The odd slot contributes equally to both 2n sums; even slots
// contribute twice their corresponding positive divisor of n.
const [aT,bT,aN,bN,aO,bO,S2,S1,O2]=vars('totalCode totalStride halfCode halfStride oddCode oddStride totalOut halfOut oddOut')
const A=ordR(twoN),B=ordR(n),C=oddR(twoN),PA=POrd(twoN),PB=POrd(n),PC=POdd(twoN)
const evenIdx=i=>mul(2,i),oddIdx=i=>s(evenIdx(i)),nextIdx=i=>s(oddIdx(i))
const prop=i=>{const [x,y,z]=vars('prefixT prefixN prefixO');return every([x,y,z],impl(le(i,n),E(aT,bT,evenIdx(i),x),E(aN,bN,i,y),E(aO,bO,evenIdx(i),z),eq(x,add(mul(2,y),z))))}
const base=gens([X,Y,Z],intros(4,via(0,sameEntry(aT,bT,0,X,0,change(q=>E(aT,bT,q,X),evenIdx(0),0,'ring','hyp'),'hyp'),add(mul(2,0),0),'ring',add(mul(2,Y),0),congr(t,add(mul(2,t),0),0,Y,sym(sameEntry(aN,bN,0,Y,0))),congr(t,add(mul(2,Y),t),0,Z,sym(sameEntry(aO,bO,0,Z,0,change(q=>E(aO,bO,q,Z),evenIdx(0),0,'ring','hyp'),'hyp'))))))
const nextIndexEq=convert(nextIdx(i),twoN,mul(2,s(i)),twoN,times(2,2,s(i),n,refl(2),'hyp'))
const oddBound=weaken(oddIdx(i),twoN,nextIndexEq)
const oldXEntry=E(aT,bT,evenIdx(i),oldX),oldYEntry=E(aN,bN,i,oldY),oldZEntry=E(aO,bO,evenIdx(i),oldZ)
const nextXEntry=E(aT,bT,nextIdx(i),X),nextZEntry=E(aO,bO,nextIdx(i),Z)
const as1=stepAt(A,aT,bT,twoN,evenIdx(i),oldX,midX,[oddBound,'hyp','hyp'])
const cs1=stepAt(C,aO,bO,twoN,evenIdx(i),oldZ,midZ,[oddBound,'hyp','hyp'])
const as2=stepAt(A,aT,bT,twoN,oddIdx(i),midX,X,[nextIndexEq,'hyp','hyp'])
const cs2=stepAt(C,aO,bO,twoN,oddIdx(i),midZ,Z,[nextIndexEq,'hyp','hyp'])
const bs=stepAt(B,aN,bN,n,i,oldY,Y)
const ih=invoke([u,v,w],[le(i,n),E(aT,bT,evenIdx(i),u),E(aN,bN,i,v),E(aO,bO,evenIdx(i),w)],eq(u,add(mul(2,v),w)),[oldX,oldY,oldZ],[weaken(i,n),'hyp','hyp','hyp'])
const oddProof=witness(i,'ring')
const notOddProof=noOdd(nextIdx(i),witness(s(i),'ring'))
const oddMid=eq(midX,add(mul(2,oldY),midZ))
const hitOdd=both('hyp',oddProof)
const missOdd=intro(mp(PA(evenIdx(i)),'hyp',left(Od(oddIdx(i)))))
const midHit=via(add(oldX,oddIdx(i)),stepYes(PA,evenIdx(i),oldX,midX,as1),
 add(add(mul(2,oldY),oldZ),oddIdx(i)),congr(t,add(t,oddIdx(i)),oldX,add(mul(2,oldY),oldZ),ih),
 add(mul(2,oldY),add(oldZ,oddIdx(i))),'ring',
 congr(t,add(mul(2,oldY),t),add(oldZ,oddIdx(i)),midZ,sym(stepYes(PC,evenIdx(i),oldZ,midZ,cs1,hitOdd))))
const midMiss=via(oldX,stepNo(PA,evenIdx(i),oldX,midX,as1),add(mul(2,oldY),oldZ),ih,
 congr(t,add(mul(2,oldY),t),oldZ,midZ,sym(stepNo(PC,evenIdx(i),oldZ,midZ,cs1,missOdd))))
const midEq=cases(oddMid,PA(evenIdx(i)),midHit,midMiss)
const evenHit=change(t=>dvd(t,twoN),mul(2,s(i)),nextIdx(i),'ring',scaleDvd(2,s(i),n))
const evenMiss=intro(mp(dvd(s(i),n),'hyp',unscaleDvd(2,s(i),n,change(t=>dvd(t,twoN),nextIdx(i),mul(2,s(i)),'ring','hyp'),nonzero(2,posSucc(1)))))
const noOddHit=intro(mp(Od(nextIdx(i)),notOddProof,right(PA(oddIdx(i)))))
const sameOdd=stepNo(PC,oddIdx(i),midZ,Z,cs2,noOddHit)
const advanceHit=via(add(midX,nextIdx(i)),stepYes(PA,oddIdx(i),midX,X,as2,evenHit),
 add(add(mul(2,oldY),midZ),nextIdx(i)),congr(t,add(t,nextIdx(i)),midX,add(mul(2,oldY),midZ)),
 add(mul(2,add(oldY,s(i))),midZ),'ring',
 add(mul(2,Y),midZ),congr(t,add(mul(2,t),midZ),add(oldY,s(i)),Y,sym(stepYes(PB,i,oldY,Y,bs))),
 congr(t,add(mul(2,Y),t),midZ,Z,sym(sameOdd)))
const advanceMiss=via(midX,stepNo(PA,oddIdx(i),midX,X,as2,evenMiss),add(mul(2,oldY),midZ),'hyp',
 add(mul(2,Y),midZ),congr(t,add(mul(2,t),midZ),oldY,Y,sym(stepNo(PB,i,oldY,Y,bs))),
 congr(t,add(mul(2,Y),t),midZ,Z,sym(sameOdd)))
const nextProof=have(oddMid,midEq,cases(eq(X,add(mul(2,Y),Z)),PB(i),advanceHit,advanceMiss))
const advance=gens([X,Y,Z],intros(4,have(nextXEntry,change(t=>E(aT,bT,t,X),evenIdx(s(i)),nextIdx(i),'ring','hyp'),have(nextZEntry,change(t=>E(aO,bO,t,Z),evenIdx(s(i)),nextIdx(i),'ring','hyp'),
 obtain(oldX,oldXEntry,readEntry(aT,bT,evenIdx(i)),obtain(oldY,oldYEntry,readEntry(aN,bN,i),obtain(oldZ,oldZEntry,readEntry(aO,bO,evenIdx(i)),obtain(midX,E(aT,bT,oddIdx(i),midX),readEntry(aT,bT,oddIdx(i)),obtain(midZ,E(aO,bO,oddIdx(i),midZ),readEntry(aO,bO,oddIdx(i)),nextProof)))))))))
const end=invoke([u,v,w],[le(n,n),E(aT,bT,twoN,u),E(aN,bN,n,v),E(aO,bO,twoN,w)],eq(u,add(mul(2,v),w)),[S2,S1,O2],[refl(n),'hyp','hyp','hyp'],spec(i,prop(i),n,induct(i,base,advance)))
const pairCore=readTrace(A,twoN,S2,aT,bT,readTrace(B,n,S1,aN,bN,readTrace(C,twoN,O2,aO,bO,end)))
lemma('scope_euler_sigma_double_pair',[n,S2,S1,O2],[Sigma(twoN,S2),Sigma(n,S1),OddSigma(twoN,O2)],eq(S2,add(mul(2,S1),O2)),pairCore)
lemma('scope_euler_sigma_double',[n,S2,S1,O2],[neg(eq(n,0)),Sigma(twoN,S2),Sigma(n,S1),OddSigma(n,O2)],eq(S2,add(mul(2,S1),O2)),obtain(z,OddSigma(twoN,z),use('scope_euler_odd_sigma_total',twoN,twoN),via(add(mul(2,S1),z),apply('scope_euler_sigma_double_pair',[n,S2,S1,z]),congr(t,add(mul(2,S1),t),z,O2,apply('scope_euler_odd_sigma_double',[n,O2,z])))))
const ids=['scope_euler_odd_sigma_double','scope_euler_sum_odd_number','scope_euler_sigma_double']
lemma('scope_euler_sigma_parity_bundle',[],[],conj(...ids.map(formula)),pack(...ids.map(id=>use(id))))
if(!process.env.EULER_PARITY_LIB)await finish(process.argv[2]??'scope_euler_sigma_parity_bundle','.work/euclid-euler')
