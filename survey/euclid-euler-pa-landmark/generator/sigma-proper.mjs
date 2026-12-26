import './sigma-traces.mjs'
import {once,parts,trace,readTrace,stepAt,POrd,ordR,Sum,Sigma,stepYes,stepNo,formula,finish} from './sigma-traces.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {refl,zero,fromEq,trans,plus,times,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posPred} from '../../tools/order.mjs'
import {pos,dvdLE,addCan} from '../../tools/divisibility.mjs'
import {nonzero,bound} from '../../tools/prime.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
const [n,l,i,j,x,y,z,a,b,d,m,h,k,t,w,u,v,A,B]=vars('n length i j x y z code stride divisor middle start end replace total u v A B')
const R=ordR(n),Pred=POrd(n)
const prefix=(L)=>{const [i,x,y]=vars('idx left right');return gens([i,x,y],intros(3,stepAt(R,a,b,L,i,x,y,[ltLe(i,k,L),'hyp','hyp'])))}
lemma('scope_euler_sigma_interval_mono',[n,l,h,k,x,y,a,b],[le(h,k),le(k,l),E(a,b,h,x),E(a,b,k,y),once(R,a,b,l)],le(x,y),apply('scope_euler_sigma_prefix_mono',[n,k,h,x,y,a,b],['hyp','hyp','hyp',prefix(l)]))
// The first positive divisor is 1, for every n including 0.
const firstStep=stepAt(R,a,b,l,0,0,x)
const firstEq=via(add(0,1),stepYes(Pred,0,0,x,firstStep,use('one_divides',n)),'ring')
lemma('scope_euler_sigma_at_one',[n,l,x,a,b],[le(1,l),E(a,b,0,0),E(a,b,1,x),once(R,a,b,l)],eq(x,1),firstEq)
// Every positive number equals its proper divisor prefix plus itself.
const stepEnd=both(intro(congr(t,add(x,t),n,s(l),'hyp')),intro(absurd(mp(dvd(s(l),n),'hyp',change(t=>dvd(t,n),n,s(l),'hyp',use('divides_self',n))))))
const graphEnd=apply('scope_euler_sigma_step',[n,l,x,add(x,n)],['hyp',stepEnd])
const fixedEnd=change(t=>Sum(n,t,add(x,n)),s(l),n,sym(),graphEnd)
lemma('scope_euler_sigma_add_self',[n,l,x,w],[eq(n,s(l)),Sum(n,l,x),Sigma(n,w)],eq(w,add(x,n)),apply('scope_euler_sigma_unique',[n,n,w,add(x,n)],['hyp',fixedEnd]))
// Any proper divisor d>1 forces at least 1+d in the proper sum.
const dLeL=unsucc(d,l,change(t=>lt(d,t),n,s(l),'hyp','hyp'))
const dPos=trans(1,2,d,posSucc(1),'hyp')
const iPos=unsucc(1,i,change(t=>le(2,t),d,s(i),'hyp','hyp'))
const iLtL=change(t=>le(t,l),d,s(i),'hyp',dLeL)
const oneLeL=trans(1,d,l,weaken(1,d),dLeL)
const firstOne=apply('scope_euler_sigma_at_one',[n,l,y,a,b],[oneLeL,'hyp','hyp','hyp'])
const firstEntry=change(t=>E(a,b,1,t),y,1,firstOne,'hyp')
const preLe=apply('scope_euler_sigma_interval_mono',[n,l,1,i,1,x,a,b],[iPos,weaken(i,l,iLtL),'hyp','hyp','hyp'])
const preStep=stepAt(R,a,b,l,i,x,z,[iLtL,'hyp',change(t=>E(a,b,t,z),d,s(i),'hyp','hyp')])
const hit=change(t=>dvd(t,n),d,s(i),'hyp','hyp')
const zEq=stepYes(Pred,i,x,z,preStep,hit)
const beforeBound=convert(s(d),z,add(1,d),add(x,s(i)),plus(1,x,d,s(i),preLe,fromEq(d,s(i))),'ring',sym(zEq))
const afterBound=apply('scope_euler_sigma_interval_mono',[n,l,d,l,z,w,a,b],[dLeL,refl(l),'hyp','hyp','hyp'])
const lower=trans(s(d),z,w,beforeBound,afterBound)
const lowerBody=readTrace(R,l,w,a,b,obtain(i,eq(d,s(i)),posPred(d,dPos),obtain(y,E(a,b,1,y),readEntry(a,b,1),have(E(a,b,1,1),firstEntry,obtain(x,E(a,b,i,x),readEntry(a,b,i),obtain(z,E(a,b,d,z),readEntry(a,b,d),lower))))))
lemma('scope_euler_proper_divisor_lower',[n,l,d,w],[eq(n,s(l)),lt(1,d),lt(d,n),dvd(d,n),Sum(n,l,w)],le(s(d),w),lowerBody)
// Any divisor of positive n is positive and ≤n.
const nNz=nonzero(n,trans(1,2,n,posSucc(1),'hyp'))
const dNz=intro(mp(eq(n,0),nNz,apply('dvd_zero_left',[n],[change(t=>dvd(t,n),d,0,'hyp','hyp')])))
const dGe1=pos(d,dNz)
const dGt1=strict(1,d,dGe1,intro(mp(eq(d,1),'hyp',sym())))
const dLtN=strict(d,n,dvdLE(d,n,'hyp','hyp'),'hyp')
const primeFwd=both('hyp',gen(d,intros(2,['dne',intro(conflict(d,1,change(t=>lt(d,t),w,1,'hyp',apply('scope_euler_proper_divisor_lower',[n,l,d,w],['hyp',dGt1,strict(d,n,dvdLE(d,n,'hyp',nNz),'hyp'),'hyp','hyp'])),dGe1))])))
lemma('scope_euler_proper_sum_one_prime',[n,l,w],[lt(1,n),eq(n,s(l)),Sum(n,l,w),eq(w,1)],Pr(n),primeFwd)
// If the sum of proper divisors divides n, it is 1 or n. Otherwise
// the sum itself is a proper divisor >1 and the lower bound is impossible.
const wNz=intro(mp(eq(n,0),nNz,apply('dvd_zero_left',[n],[change(t=>dvd(t,n),w,0,'hyp','hyp')])))
const wGe1=pos(w,wNz)
const wGt1=strict(1,w,wGe1,intro(mp(eq(w,1),'hyp',sym())))
const wLtN=strict(w,n,dvdLE(w,n,'hyp',nNz),'hyp')
const sumDvdProof=intro(['dne',intro(mp(lt(w,w),use('lt_irrefl',w),apply('scope_euler_proper_divisor_lower',[n,l,w,w],['hyp',wGt1,wLtN,'hyp','hyp'])))])
lemma('scope_euler_proper_sum_dvd',[n,l,w],[lt(1,n),eq(n,s(l)),Sum(n,l,w),dvd(w,n)],either(eq(w,1),eq(w,n)),sumDvdProof)
// Reverse direction: for prime n, among proper positive divisors only 1
// contributes. Induct over the same actual weighted beta trace.
const prop=i=>{const [x]=vars('prefixValue');return every([x],impl(le(i,l),E(a,b,i,x),and(imp(eq(i,0),eq(x,0)),imp(neg(eq(i,0)),eq(x,1)))))}
const base=gen(x,intros(2,both(intro(sameEntry(a,b,0,x,0)),intro(absurd(mp(eq(0,0),'hyp','rfl'))))))
const oldInv=invoke([u],[le(i,l),E(a,b,i,u)],and(imp(eq(i,0),eq(u,0)),imp(neg(eq(i,0)),eq(u,1))),[y],[weaken(i,l),'hyp'])
const ys=stepAt(R,a,b,l,i,y,x)
const iZero=mp(eq(i,0),left(imp(neg(eq(i,0)),eq(y,1)),oldInv))
const firstHit=change(t=>dvd(s(t),n),0,i,sym(),use('one_divides',n))
const initialEq=via(add(y,s(i)),stepYes(Pred,i,y,x,ys,firstHit),add(0,s(i)),congr(t,add(t,s(i)),y,0,iZero),add(0,1),congr(t,add(0,s(t)),i,0),'ring')
const iPos2=pos(i)
const notOne=intro(conflict(1,s(i),succLe(1,i,iPos2),fromEq(s(i),1)))
const primeNotDiv=intro(conflict(s(i),n,leLt(s(i),l,n,'hyp',fromEq(s(l),n,sym())),
 fromEq(n,s(i),sym(invoke([d],[dvd(d,n),neg(eq(d,1))],eq(d,n),[s(i)],['hyp',notOne],right(lt(1,n),'hyp'))))))
const oldEq=mp(neg(eq(i,0)),right(imp(eq(i,0),eq(y,0)),oldInv))
const stay=via(y,stepNo(Pred,i,y,x,ys,primeNotDiv),oldEq)
const advance=gen(x,intros(2,obtain(y,E(a,b,i,y),readEntry(a,b,i),both(intro(absurd(mp(eq(s(i),0),nonzero(s(i),posSucc(i))))),intro(cases(eq(x,1),eq(i,0),initialEq,stay))))))
const end=invoke([u],[le(l,l),E(a,b,l,u)],and(imp(eq(l,0),eq(u,0)),imp(neg(eq(l,0)),eq(u,1))),[w],[refl(l),'hyp'],spec(i,prop(i),l,induct(i,base,advance)))
const lNz=intro(conflict(1,n,bound(n),fromEq(n,1,via(s(l),'hyp',congr(t,s(t),l,0)))))
const primeBack=readTrace(R,l,w,a,b,mp(neg(eq(l,0)),right(imp(eq(l,0),eq(w,0)),end),lNz))
lemma('scope_euler_prime_proper_sum_one',[n,l,w],[Pr(n),eq(n,s(l)),Sum(n,l,w)],eq(w,1),primeBack)
const posN=trans(1,2,n,posSucc(1),bound(n)),nPred=posPred(n,posN)
const primeSum=obtain(l,eq(n,s(l)),nPred,obtain(w,Sum(n,l,w),use('scope_euler_sigma_total',n,l),via(add(w,n),apply('scope_euler_sigma_add_self',[n,l,w,x]),congr(t,add(t,n),w,1,apply('scope_euler_prime_proper_sum_one',[n,l,w])))))
lemma('scope_euler_sigma_prime',[n,x],[Pr(n),Sigma(n,x)],eq(x,add(1,n)),primeSum)
const ids=['scope_euler_sigma_add_self','scope_euler_proper_divisor_lower','scope_euler_proper_sum_one_prime','scope_euler_proper_sum_dvd','scope_euler_prime_proper_sum_one','scope_euler_sigma_prime']
lemma('scope_euler_proper_sum_bundle',[],[],conj(...ids.map(formula)),pack(...ids.map(id=>use(id))))
if(!process.env.EULER_PROPER_LIB)await finish(process.argv[2]??'scope_euler_proper_sum_bundle','.work/euclid-euler')
