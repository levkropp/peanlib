import '../tools/proofs.mjs'
import './cyclic-four-mul-helpers.mjs'
import './prime-cyclic-complete-helpers.mjs'
import {splitRep} from './prime-cyclic-orders-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack,lower,entries} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,cancelMulLt,times,trans,notLt,opposite,prev,posPred,plus} from '../tools/order.mjs'
import {power as P,modEq as M,coprime as C,odd as O} from '../tools/graphs.mjs'
import {divides as dvd,prime as Pr,either} from '../tools/sequence.mjs'
import {forward,reverse,pos,iff,factor,dvdLE} from '../tools/divisibility.mjs'
import {primeC,primeNu,bound,nonzero,nonunit} from '../tools/prime.mjs'
import {withPrime} from '../tools/prime-divisors.mjs'
import {powPos} from '../tools/fact.mjs'
import {zeroPower,onePower,peelPower} from '../tools/power.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {flipC} from '../tools/coprime.mjs'
import {selfDvd} from '../tools/euclid.mjs'
import {readFileSync} from 'node:fs'
const [n,p,e,Q,d,g,h,k,x,y,z,A,B,X,Y,U0,V0,N0]=vars('n prime exponent part cofactor gen inverse k x y z A B X Y U V predecessor')
const t=v("temporary")
const U=(m,x,y)=>conj(lt(x,m),lt(y,m),M(m,mul(x,y),1));
const Reach=(m,g,h,x)=>{const [k,z]=vars('exponent value');return exists([k,z],either(and(P(g,k,z),M(m,z,x)),and(P(h,k,z),M(m,z,x))))}
const PosReach=(m,g,x)=>{const [k,z]=vars('bounded exponent value');return exists([k,z],conj(lt(k,m),P(g,k,z),M(m,z,x)))}
const Cyc=(m)=>{const [g,h,x,y]=vars('generator inverse unit unitInverse');return exists([g,h],and(U(m,g,h),every([x,y],imp(U(m,x,y),Reach(m,g,h,x)))))}
const PosCyc=(m)=>{const [g,h,x,y]=vars('generator inverse unit unitInverse');return exists([g,h],and(U(m,g,h),every([x,y],imp(U(m,x,y),PosReach(m,g,x)))))}
const nc=(m,g,h)=>{const [x,e,z]=vars('obstruction unit exponent pow');return ex(x,and(U(m,x,x),every([e,z],and(impl(P(g,e,z),M(m,z,x),'bot'),impl(P(h,e,z),M(m,z,x),'bot')))))}
const NC=(m)=>{const [g,h]=vars('generator inverse');return every([g,h],imp(U(m,g,h),nc(m,g,h)))}
const posLaw=(m,g)=>{const [x,y]=vars('unit inverse');return every([x,y],imp(U(m,x,y),PosReach(m,g,x)))}
const posSigned=obtainAll([g,h],and(U(n,g,h),posLaw(n,g)),'hyp',unpack([U(n,g,h),posLaw(n,g)],'hyp',witnesses([g,h],both('hyp',gens([x,y],intro(obtainAll([k,z],conj(lt(k,n),P(g,k,z),M(n,z,x)),invoke([X,Y],[U(n,X,Y)],PosReach(n,g,X),[x,y]),unpack([lt(k,n),P(g,k,z),M(n,z,x)],'hyp',witnesses([k,z],intro(absurd(mp(and(P(g,k,z),M(n,z,x)),'hyp',both('hyp','hyp')))))))))))))
lemma('cyclic_positive_graph_signed',[n],[PosCyc(n)],Cyc(n),posSigned)
const lift=(t,env=[])=>{if(Array.isArray(t)){if(t[0]==='v')return env[t[1]];if(t[0]==='all'||t[0]==='ex'){const q=v('binder');return (t[0]==='all'?all:ex)(q,lift(t[1],[q,...env]))}return t.map(a=>lift(a,env))}return t}
const powerCert=lift(JSON.parse(readFileSync('.work/prime-power-split-exact/original-full-target.json')))
const posPrem=(p)=>ltLe(0,2,p,witness(1,'ring'),bound(p))
const oddPrimeLower=p=>forward(O(p),le(3,p),apply('nat_prime_odd_iff',[p]))
const [N1,E1,M1]=vars('fresh predecessor exponent modulus');const liftedPower=invoke([N1,E1,M1],[Pr(s(N1)),le(3,s(N1)),P(s(N1),E1,M1)],PosCyc(M1),[N0,e,n],[change(Pr,p,s(N0),'hyp','hyp'),change(q=>le(3,q),p,s(N0),'hyp',oddPrimeLower(p)),change(q=>P(q,e,n),p,s(N0),'hyp','hyp')],'hyp')
const posC=obtain(N0,eq(p,s(N0)),posPred(p,posPrem(p)),apply('cyclic_positive_graph_signed',[n],[liftedPower]))
lemma('cyclic_odd_prime_power_graph',[p,e,n],[powerCert,Pr(p),O(p),P(p,e,n)],Cyc(n),posC)
const expBound=e=>all(z,imp(P(p,e,z),le(e,z)))
const prevExp=invoke([X],[P(p,e,X)],le(e,X),[Q])
const pPos=ltLe(0,2,p,witness(1,'ring'),'hyp')
const qPos=powPos(p,e,Q,pPos,'hyp')
const succQ=change(t=>le(t,add(Q,Q)),add(Q,1),s(Q),'ring',plus(Q,Q,1,Q,refl(Q),qPos))
const twiceQ=change(t=>le(s(Q),t),add(Q,Q),mul(Q,2),'ring',succQ)
const grow=trans(s(Q),mul(Q,2),mul(Q,p),twiceQ,times(Q,Q,2,p,refl(Q),'hyp'))
const expStep=gen(z,intro(peelPower(p,e,z,Q,change(t=>le(s(e),t),mul(Q,p),z,sym(),trans(s(e),s(Q),mul(Q,p),succLe(e,Q,prevExp),grow)))))
lemma('cyclic_power_exp_bound',[p],[le(2,p)],all(e,expBound(e)),induct(e,gen(z,intro(zero(z))),expStep))
const Rep=n=>{const [p,e]=vars('prime exponent');return exists([p,e],conj(Pr(p),O(p),P(p,e,n)))}
const Bound=n=>{const [p,e]=vars('bounded prime exponent');return exists([p,e],conj(le(p,n),le(e,n),Pr(p),O(p),P(p,e,n)))}
const RepB=n=>either(eq(n,1),Bound(n))
const p3Proof=withPrime(3,p,change(Pr,p,3,eqLE(p,3,dvdLE(p,3,'hyp',nonzero(3,witness(2,'ring'))),forward(O(p),le(3,p),apply('nat_prime_odd_iff',[p]),apply('odd_of_dvd_nat',[p,3],[witness(1,'ring'),'hyp']))),'hyp'),nonunit(3,witness(1,'ring')))
lemma('cyclic_prime_three',[],[],Pr(3),p3Proof)
const repOne=change(q=>Rep(q),1,n,sym(),witnesses([3,0],pack(use('cyclic_prime_three'),witness(1,'ring'),use('power_start',3))))
const repOther=obtainAll([p,e],conj(le(p,n),le(e,n),Pr(p),O(p),P(p,e,n)),mp(neg(eq(n,1)),'hyp','hyp'),unpack([le(p,n),le(e,n),Pr(p),O(p),P(p,e,n)],'hyp',witnesses([p,e],pack('hyp','hyp','hyp'))))
lemma('cyclic_bound_rep_to_rep',[n],[RepB(n)],Rep(n),cases(Rep(n),eq(n,1),repOne,repOther))
const expNZ=intro(mp(dvd(p,d),'hyp',change(t=>dvd(p,t),n,d,via(mul(Q,d),'hyp',mul(1,d),congr(t,mul(t,d),Q,1,zeroPower(p,Q,change(t=>P(p,t,Q),e,0,'hyp','hyp'))),'ring'),'hyp')))
const qGe=apply('power_mono_exponent',[p,1,e,p,Q],[posPrem(p),pos(e),onePower(p),'hyp'])
const qOdd=apply('odd_of_dvd_nat',[Q,n],['hyp',witness(d,sym())])
const dOdd=apply('odd_of_dvd_nat',[d,n],['hyp',witness(Q,via(mul(Q,d),'ring',sym()))])
const pOdd=apply('odd_of_dvd_nat',[p,n])
const qCP=flipC(d,Q,invoke([X],[P(p,e,X)],C(d,X),[Q],['hyp'],spec(A,all(X,imp(P(p,A,X),C(d,X))),e,apply('primitive_coprime_power',[d,p],[flipC(p,d,primeC(p,d,'hyp','hyp'))]))))
const normN=via(mul(Q,d),'hyp',mul(Q,1),congr(t,mul(Q,t),d,1),'ring')
const expLe=invoke([X],[P(p,e,X)],le(e,X),[Q],['hyp'],spec(A,all(X,imp(P(p,A,X),le(A,X))),e,apply('cyclic_power_exp_bound',[p],[bound(p)])))
const boundWitness=intro(witnesses([p,e],pack(change(t=>le(p,t),Q,n,sym(normN),qGe),change(t=>le(e,t),Q,n,sym(normN),expLe),'hyp','hyp',change(t=>P(p,e,t),Q,n,sym(normN),'hyp'))))
const badC=apply('scope_cyclic_product_obstruction',[Q,d],[ltLe(2,p,Q,oddPrimeLower(p),qGe),apply('cyclic_odd_gt_two',[d],[dOdd,'hyp']),qCP])
const noCyc=absurd(mp(Cyc(mul(Q,d)),apply('cyclic_no_graph',[mul(Q,d)],[badC]),change(Cyc,n,mul(Q,d),'hyp','hyp')))
const splitCase=obtainAll([e,Q,d],conj(P(p,e,Q),eq(n,mul(Q,d)),neg(dvd(p,d))),mp(lt(0,n),spec(A,imp(lt(0,A),splitRep(p,A)),n,apply('primitive_prime_power_split',[p])),ltLe(0,2,n,witness(1,'ring'),weaken(2,n,apply('cyclic_odd_gt_two',[n])))),unpack([P(p,e,Q),eq(n,mul(Q,d)),neg(dvd(p,d))],'hyp',have(neg(eq(e,0)),expNZ,have(O(p),pOdd,cases(RepB(n),eq(d,1),boundWitness,noCyc)))))
const nontriv=withPrime(n,p,splitCase,'hyp')
lemma('cyclic_odd_to_bound_rep',[n],[O(n),Cyc(n)],RepB(n),cases(RepB(n),eq(n,1),intro(absurd(mp(eq(n,1),'hyp','hyp'))),nontriv))
const repCyc=obtainAll([p,e],conj(Pr(p),O(p),P(p,e,n)),'hyp',unpack([Pr(p),O(p),P(p,e,n)],'hyp',apply('cyclic_odd_prime_power_graph',[p,e,n])))
lemma('cyclic_odd_rep_to_graph',[n],[powerCert,Rep(n)],Cyc(n),repCyc)
const oddFull=n=>and(iff(Cyc(n),Rep(n)),imp(Cyc(n),RepB(n)))
const iffForward=intro(apply('cyclic_bound_rep_to_rep',[n],[apply('cyclic_odd_to_bound_rep',[n])]))
lemma('scope_cyclic_odd_prime_power_iff',[n],[powerCert,O(n)],oddFull(n),both(both(iffForward,intro(apply('cyclic_odd_rep_to_graph',[n]))),intro(apply('cyclic_odd_to_bound_rep',[n]))))
const fwdEntry=entries.get('cyclic_odd_to_bound_rep');const fwdCert=lift(lower(every(fwdEntry.xs,impl(...fwdEntry.hs,fwdEntry.goal))))
const fwdAt=invoke([A],[O(A),Cyc(A)],RepB(A),[n],['hyp','hyp'],'hyp')
lemma('scope_cyclic_odd_prime_power_terminal',[],[powerCert,fwdCert],all(n,imp(O(n),oddFull(n))),gen(n,intro(both(both(intro(apply('cyclic_bound_rep_to_rep',[n],[fwdAt])),intro(apply('cyclic_odd_rep_to_graph',[n]))),intro(fwdAt)))))
