import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans} from '../../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {reverse,forward,pos,iff} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {sub} from '../../tools/graphs.mjs'
import {count} from '../../tools/count-graph.mjs'
import {declareCount} from '../../tools/counting.mjs'
const [n,m,k,i,a,b,c,d,x,y,z,j,l,r,p]=vars('pcN pcM pcK pci pcA pcB pcC pcD pcX pcY pcZ pcJ pcL pcR pcP')
export const primeCountingBelow=(n,z)=>count(Pr,n,z)
export const primeCounting=(n,z)=>primeCountingBelow(s(n),z)
const B=primeCountingBelow,A=primeCounting
declareCount('scope_prime_count',[],Pr)
const total=(n,x,body)=>obtain(x,B(n,x),use('scope_prime_count_total',n),body)
const unique=(n,x,y,p='hyp',q='hyp')=>{const [i,u,w]=vars('uniN uniX uniY');return invoke([i,u,w],[B(i,u),B(i,w)],eq(u,w),[n,x,y],[p,q],use('scope_prime_count_unique'))}
const step=(n,x,y)=>apply('scope_prime_count_at_succ',[n,x,y])
const stepHit=(n,x,y)=>mp(Pr(n),left(imp(neg(Pr(n)),eq(y,x)),step(n,x,y)))
const stepMiss=(n,x,y)=>mp(neg(Pr(n)),right(imp(Pr(n),eq(y,s(x))),step(n,x,y)))
const zeroPrime=intro(conflict(1,0,bound(0),zero(1)))
const onePrime=intro(mp(lt(1,1),use('lt_irrefl',1),bound(1)))
const belowZero=use('scope_prime_count_start')
const belowOne=apply('scope_prime_count_miss',[0,0],[belowZero,zeroPrime])
const belowTwo=apply('scope_prime_count_miss',[1,0],[belowOne,onePrime])
const belowThree=apply('scope_prime_count_hit',[2,0],[belowTwo,use('nat_prime_two')])
lemma('scope_prime_count_below_one',[],[],B(1,0),belowOne)
lemma('scope_prime_count_below_two',[],[],B(2,0),belowTwo)
lemma('scope_prime_count_below_three',[],[],B(3,1),belowThree)
lemma('scope_prime_count_zero',[],[],all(x,imp(A(0,x),eq(x,0))),gen(x,intro(unique(1,x,0,'hyp',belowOne))))
lemma('scope_prime_count_one',[],[],all(x,imp(A(1,x),eq(x,0))),gen(x,intro(unique(2,x,0,'hyp',belowTwo))))
lemma('scope_prime_count_succ_eq',[n],[],every([x,y],impl(A(n,x),B(add(n,1),y),eq(x,y))),gens([x,y],intros(2,unique(s(n),x,y,'hyp',change(t=>B(t,y),add(n,1),s(n),'ring','hyp')))))
const stepMono=cases(le(x,y),Pr(n),trans(x,s(x),y,use('le_succ',x),fromEq(s(x),y,sym(stepHit(n,x,y)))),fromEq(x,y,sym(stepMiss(n,x,y))))
lemma('scope_prime_count_step_mono',[n,x,y],[B(n,x),B(s(n),y)],le(x,y),stepMono)
const monoProp=k=>every([x,y],impl(B(n,x),B(add(n,k),y),le(x,y)))
const mBase=gens([x,y],intros(2,fromEq(x,y,unique(n,x,y,'hyp',change(t=>B(t,y),add(n,0),n,'ring','hyp')))))
const mStep=gens([x,y],intros(2,total(add(n,k),z,trans(x,z,y,invoke([j,l],[B(n,j),B(add(n,k),l)],le(j,l),[x,z]),apply('scope_prime_count_step_mono',[add(n,k),z,y],['hyp',change(t=>B(t,y),add(n,s(k)),s(add(n,k)),'ring','hyp')])))))
lemma('scope_prime_count_mono_add',[n],[],all(k,monoProp(k)),induct(k,mBase,mStep))
const monoViaGap=obtain(k,eq(add(n,k),m),'hyp',invoke([j,l,r],[B(n,l),B(add(n,j),r)],le(l,r),[k,x,y],['hyp',change(t=>B(t,y),m,add(n,k),sym(),'hyp')],use('scope_prime_count_mono_add',n)))
lemma('scope_prime_count_mono_below',[n,m],[le(n,m)],every([x,y],impl(B(n,x),B(m,y),le(x,y))),gens([x,y],intros(2,monoViaGap)))
lemma('scope_prime_count_mono_le',[n,m],[le(n,m)],every([x,y],impl(A(n,x),A(m,y),le(x,y))),gens([x,y],intros(2,invoke([j,l],[B(s(n),j),B(s(m),l)],le(j,l),[x,y],['hyp','hyp'],apply('scope_prime_count_mono_below',[s(n),s(m)],[succLe(n,m)])))))
const zBelowAt=n=>all(x,imp(B(n,x),eq(x,0)))
const forwardZero=notLt(2,n,intro(total(n,x,have(eq(x,0),invoke([j],[B(n,j)],eq(j,0),[x]),mp(lt(0,0),use('lt_irrefl',0),change(t=>lt(0,t),x,0,'hyp',invoke([j,l],[B(3,j),B(n,l)],le(j,l),[1,x],[belowThree,'hyp'],apply('scope_prime_count_mono_below',[3,n]))))))))
const backZero=gen(x,intro(eqLE(x,0,invoke([j,l],[B(n,j),B(2,l)],le(j,l),[x,0],['hyp',belowTwo],apply('scope_prime_count_mono_below',[n,2])),zero(x))))
lemma('scope_prime_count_below_zero_iff',[n],[],iff(zBelowAt(n),le(n,2)),both(intro(forwardZero),intro(backZero)))
const zAt=n=>all(x,imp(A(n,x),eq(x,0)))
const fZero=unsucc(n,1,forward(zBelowAt(s(n)),le(s(n),2),use('scope_prime_count_below_zero_iff',s(n))))
const bZero=reverse(zBelowAt(s(n)),le(s(n),2),use('scope_prime_count_below_zero_iff',s(n)),succLe(n,1))
lemma('scope_prime_count_zero_iff',[n],[],iff(zAt(n),le(n,1)),both(intro(fZero),intro(bZero)))
const subCancelCase=change(t=>B(t,x),s(a),n,via(add(1,a),'ring',apply('sub_add_cancel',[n,1,a],['hyp',pos(n)])),'hyp')
const subOne=cases(eq(x,y),eq(n,0),via(0,unique(1,x,0,change(t=>B(s(t),x),a,0,apply('sub_eq_zero',[n,1,a],['hyp',change(t=>le(t,1),0,n,sym(),zero(1))]),'hyp'),belowOne),sym(apply('scope_prime_count_at_zero',[y],[change(t=>B(t,y),n,0,'hyp','hyp')]))),unique(n,x,y,subCancelCase,'hyp'))
lemma('scope_prime_count_sub_one',[n],[],every([a,x,y],impl(sub(n,1,a),A(a,x),B(n,y),eq(x,y))),gens([a,x,y],intros(3,subOne)))
const belowWitness=(n,t)=>{const k=v('witnessBound');return ex(k,and(le(k,n),B(k,t)))}
const intermediate=n=>every([x,r],impl(B(n,x),le(r,x),belowWitness(n,r)))
const startEq=eqLE(r,0,change(t=>le(r,t),x,0,apply('scope_prime_count_at_zero',[x]),'hyp'),zero(r))
const interBase=gens([x,r],intros(2,witness(0,both(refl(0),change(t=>B(0,t),0,r,sym(startEq),belowZero)))))
const earlyInter=obtain(k,and(le(k,n),B(k,r)),invoke([j,l],[B(n,j),le(l,j)],belowWitness(n,l),[z,r]),unpack([le(k,n),B(k,r)],'hyp',witness(k,both(trans(k,n,s(n),'hyp',use('le_succ',n)),'hyp'))))
const stepHitAt=stepHit(n,z,x)
const stepMissAt=stepMiss(n,z,x)
const eqTarget=eqLE(r,s(z),change(t=>le(r,t),x,s(z),stepHitAt,'hyp'),notLe(r,z,'hyp'))
const lateHit=witness(s(n),both(refl(s(n)),change(t=>B(s(n),t),x,r,via(s(z),stepHitAt,sym(eqTarget)),'hyp')))
const lateMiss=absurd(mp(le(r,z),'hyp',change(t=>le(r,t),x,z,stepMissAt,'hyp')))
const interStep=gens([x,r],intros(2,total(n,z,cases(belowWitness(s(n),r),le(r,z),earlyInter,cases(belowWitness(s(n),r),Pr(n),lateHit,lateMiss)))))
lemma('scope_prime_count_intermediate',[],[],all(n,intermediate(n)),induct(n,interBase,interStep))
const surjBelow=t=>ex(n,B(n,t))
const primeAbove=apply('nat_exists_infinite_primes',[n])
const advanceCount=apply('scope_prime_count_hit',[m,x])
const tLeX=invoke([j,l],[B(n,j),B(m,l)],le(j,l),[r,x],['hyp','hyp'],apply('scope_prime_count_mono_below',[n,m]))
const hitRange=invoke([j,l,k],[B(j,l),le(k,l)],belowWitness(j,k),[s(m),s(x),s(r)],[advanceCount,succLe(r,x,tLeX)],use('scope_prime_count_intermediate'))
const surjStep=obtain(n,B(n,r),'hyp',obtain(m,and(le(n,m),Pr(m)),primeAbove,unpack([le(n,m),Pr(m)],'hyp',total(m,x,obtain(k,and(le(k,s(m)),B(k,s(r))),hitRange,witness(k,right(le(k,s(m)),'hyp')))))))
lemma('scope_prime_count_surj_below_value',[],[],all(r,surjBelow(r)),induct(r,witness(0,belowZero),surjStep))
const atBelow=(n,t)=>{const u=v('val');return all(u,imp(B(n,u),eq(u,t)))}
const atLe=(n,t)=>{const u=v('val');return all(u,imp(A(n,u),eq(u,t)))}
const surjBelowProof=obtain(n,B(n,r),invoke([j],[],surjBelow(j),[r],[],use('scope_prime_count_surj_below_value')),witness(n,gen(x,intro(unique(n,x,r)))))
lemma('scope_prime_count_surj_below',[],[],all(r,ex(n,atBelow(n,r))),gen(r,surjBelowProof))
const subOneEq=invoke([j,l,k],[sub(n,1,j),A(j,l),B(n,k)],eq(l,k),[a,x,r],['hyp','hyp','hyp'],use('scope_prime_count_sub_one',n))
const surjLeProof=obtain(n,B(n,r),invoke([j],[],surjBelow(j),[r],[],use('scope_prime_count_surj_below_value')),obtain(a,sub(n,1,a),use('sub_total',n,1),witness(a,gen(x,intro(subOneEq)))))
lemma('scope_prime_count_surj',[],[],all(r,ex(n,atLe(n,r))),gen(r,surjLeProof))
import {factorial as F} from '../../tools/graphs.mjs'
import {factNz} from '../../tools/fact.mjs'
import {withPrime} from '../../tools/prime-divisors.mjs'
import {addRightCan,dvdLE} from '../../tools/divisibility.mjs'
import {opposite} from '../../tools/order.mjs'
const nFact=f=>F(n,f)
const successor=add(a,1)
const factHas=invoke([j],[F(n,j)],dvd(p,j),[a],['hyp'],apply('nat_dvd_factorial',[p,n],[weaken(1,p,bound(p)),'hyp']))
const noSmall=intro(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),apply('dvd_remove_left',[p,a,1],[factHas])))
const notOne=intro(mp(eq(a,0),factNz(n,a),addRightCan(a,0,1,via(1,'hyp','ring'))))
const succNe0=intro(mp(eq(s(a),0),['nz',a],via(successor,'ring','hyp')))
const primeBound=withPrime(successor,p,witness(p,both(opposite(p,n,noSmall),both('hyp',dvdLE(p,successor,'hyp',succNe0)))),notOne)
lemma('scope_prime_count_euclid_bounded',[n,a],[F(n,a)],ex(p,conj(le(n,p),Pr(p),le(p,successor))),primeBound)
const stepBound=add(a,3)
const witnessBound=(a,x)=>{const y=v('boundedWitness');return ex(y,and(lt(y,add(a,3)),B(y,s(x))))}
const pLe=change(t=>le(s(p),t),s(add(a,1)),add(a,2),'ring',succLe(p,successor,'hyp'))
const hitCount=apply('scope_prime_count_hit',[p,z])
const xLeZ=invoke([j,l],[B(n,j),B(p,l)],le(j,l),[x,z],['hyp','hyp'],apply('scope_prime_count_mono_below',[n,p]))
const interHit=invoke([j,l,k],[B(j,l),le(k,l)],belowWitness(j,k),[s(p),s(z),s(x)],[hitCount,succLe(x,z,xLeZ)],use('scope_prime_count_intermediate'))
const finalBound=change(t=>lt(y,t),s(add(a,2)),stepBound,'ring',leLt(y,add(a,2),s(add(a,2)),trans(y,s(p),add(a,2),'hyp',pLe),refl(s(add(a,2)))))
const boundedStep=obtain(p,conj(le(n,p),Pr(p),le(p,successor)),apply('scope_prime_count_euclid_bounded',[n,a]),unpack([le(n,p),Pr(p),le(p,successor)],'hyp',total(p,z,obtain(y,and(le(y,s(p)),B(y,s(x))),interHit,unpack([le(y,s(p)),B(y,s(x))],'hyp',witness(y,both(finalBound,'hyp')))))))
lemma('scope_prime_count_bounded_step',[n,x,a],[B(n,x),F(n,a)],witnessBound(a,x),boundedStep)
const stepLaw=every([n,x,a],impl(B(n,x),F(n,a),witnessBound(a,x)))
lemma('scope_prime_count_constructive_surj',[],[],conj(B(0,0),A(0,0),stepLaw),both(belowZero,both(belowOne,use('scope_prime_count_bounded_step'))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_prime_count_')).map(([id,r])=>[id,r.formula,r.script])
