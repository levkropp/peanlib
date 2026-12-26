import './carry-helper.mjs'
import {factFac as FF,readFactFac,factorization as Fac} from './factorization-helpers.mjs'
import {vars,add,mul,s,eq,lt,le,neg,and,conj,imp,impl,all,every,exists,gen,gens,intro,intros,both,pack,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,cases,congr,mp,request} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr} from '../../tools/sequence.mjs'
import {division as D,quotient as Q,power as P,choose as Choose,factorial as F} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,weaken,notLe,change,ltLe} from '../../tools/order.mjs'
import {choosePos} from '../../tools/choose.mjs'
import {factNz,factPos} from '../../tools/fact.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {posMul} from '../../tools/order.mjs'
import {addCan,addRightCan} from '../../tools/divisibility.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [p,n,k,l,i,j,d,a,b,c,rA,rB,rC,t,h,A,B,C,AA,BB,CC,V,W,X,V0,W0,X0,x,y,z,ac,as,bc,bs,cc,cs,tc,ts,va,vb,vc,nxtA,nxtB,nxtC,nxtT,bit,oldA,oldB,oldC,oldT,oldVA,oldVB,oldVC,u1,u2,u3,u4,u5,u6]=vars('p n k len i j d a b c ra rb rc count h A B C AA BB CC V W X V0 W0 X0 x y z ac as bc bs cc cs tc ts va vb vc nextA nextB nextC nextT bit oldA oldB oldC oldT oldVA oldVB oldVC u1 u2 u3 u4 u5 u6')
const part=add(rA,rB), carry=add(add(a,b),h), sum=add(n,k), carryCases=[imp(lt(part,d),eq(h,0)),imp(le(d,part),eq(h,1))]
const eqq=eq(add(mul(d,c),rC),add(add(mul(d,a),rA),add(mul(d,b),rB)))
const divParts=(x,q,r)=>[lt(r,d),eq(add(mul(d,q),r),x)]
const directParts=[D(n,d,a,rA),D(k,d,b,rB),D(sum,d,c,rC),...carryCases]
const calc=apply('scope_choose_carry_quotient_cases',[d,a,b,rA,rB,c,rC],['hyp','hyp','hyp','hyp'])
const no=mp(lt(part,d),['left',carryCases[1],calc],notLe(d,part,'hyp')) // replaced below: project actual quotient case separately
const c0=imp(lt(part,d),eq(c,add(a,b))),c1=imp(le(d,part),eq(c,add(add(a,b),1)))
const yesH=mp(le(d,part),'hyp'),noH=mp(lt(part,d),'hyp',notLe(d,part,'hyp'))
const proveCarry=have(eqq,via(sum,'hyp',sym()),unpack([c0,c1],calc,cases(eq(c,carry),le(d,part),via(add(add(a,b),1),mp(le(d,part),'hyp'),rw(h,1,yesH)),via(add(a,b),mp(lt(part,d),'hyp',notLe(d,part,'hyp')),rw(h,0,noH)))))
// Explicit decomposition substitution instead of relying on equality search for the two summands.
const decomp=via(sum,'hyp',add(add(mul(d,a),rA),k),congr(t,add(t,k),n,add(mul(d,a),rA),sym()),congr(t,add(add(mul(d,a),rA),t),k,add(mul(d,b),rB),sym()))
const oneStep=have(eqq,decomp,unpack([c0,c1],calc,cases(eq(c,carry),le(d,part),via(add(add(a,b),1),mp(le(d,part),'hyp'),rw(h,1,yesH)),via(add(a,b),mp(lt(part,d),'hyp',notLe(d,part,'hyp')),rw(h,0,noH)))))
const unfold=(ds,body)=>ds.reduceRight((f,[x,q,r])=>unpack(divParts(x,q,r),'hyp',f),body)
lemma('scope_kummer_carry_graph',[n,k,d,a,b,c,rA,rB,rC,h],directParts,eq(c,carry),unfold([[n,a,rA],[k,b,rB],[sum,c,rC]],oneStep))
// Equality invariant and exact algebra for a telescope step.
const inv=(a,b,c,t)=>eq(add(add(add(c,V0),W0),t),add(add(X0,a),b))
const prev=inv(V,W,X,t),next=inv(AA,BB,CC,add(t,h)),ll=add(add(add(CC,V0),W0),add(t,h)),rr=add(add(X0,AA),BB),extra=add(a,b)
const recA=eq(V,add(AA,a)),recB=eq(W,add(BB,b)),recC=eq(X,add(CC,c)),carryEq=eq(c,carry)
const prevL=add(add(add(X,V0),W0),t),prevR=add(add(X0,V),W)
const bridge=via(prevL,rw(X,add(CC,c),'hyp',rw(c,carry,'hyp')) ,prevR,'hyp',rw(V,add(AA,a),'hyp',rw(W,add(BB,b),'hyp')))
lemma('scope_kummer_telescope_algebra',[V0,W0,X0,V,W,X,AA,BB,CC,a,b,c,t,h],[prev,recA,recB,recC,carryEq],next,addRightCan(ll,rr,extra,bridge))
const R=n=>[n];const ent=(aa,bb,ccc,tt,i)=>[E(ac,as,i,aa),E(bc,bs,i,bb),E(cc,cs,i,ccc),E(tc,ts,i,tt)]
const stepParts=(i,a,b,c,t,na,nb,nc,H,d,rA,rB,rC)=>[Q(a,p,na),Q(b,p,nb),Q(c,p,nc),P(p,s(i),d),D(n,d,na,rA),D(k,d,nb,rB),D(sum,d,nc,rC),imp(lt(add(rA,rB),d),eq(H,0)),imp(le(d,add(rA,rB)),eq(H,1)),...ent(na,nb,nc,add(t,H),s(i))]
const stepWitness=(i,a,b,c,t)=>exists([nxtA,nxtB,nxtC,bit,d,rA,rB,rC],conj(...stepParts(i,a,b,c,t,nxtA,nxtB,nxtC,bit,d,rA,rB,rC)))
const traceStep=every([i,a,b,c,t],impl(lt(i,l),...ent(a,b,c,t,i),stepWitness(i,a,b,c,t)))
const at=i=>{const [a,b,c,t,V,W,X]=vars("localA localB localC localT localVA localVB localVC");return imp(le(i,l),every([a,b,c,t,V,W,X],impl(...ent(a,b,c,t,i),FF(a,p,V),FF(b,p,W),FF(c,p,X),inv(V,W,X,t))))}
const factUnique=(a,b,v,w,e)=>apply('scope_factorization_factfac_unique',[b,p,v,w],[change(t=>FF(t,p,v),a,b,e,'hyp'),'hyp'])
const base=intro(gens([a,b,c,t,V,W,X],intros(7,rw(V,V0,factUnique(a,n,V,V0,sameEntry(ac,as,0,a,n)),rw(W,W0,factUnique(b,k,W,W0,sameEntry(bc,bs,0,b,k)),rw(X,X0,factUnique(c,sum,X,X0,sameEntry(cc,cs,0,c,sum)),rw(t,0,sameEntry(tc,ts,0,t,0))))))))
const [aa,bb,ccc,tt,vv,ww,xx]=vars('step0A step0B step0C step0Count step0ValA step0ValB step0ValC')
const oldEntries=ent(oldA,oldB,oldC,oldT,i)
const oldVals=[FF(oldA,p,oldVA),FF(oldB,p,oldVB),FF(oldC,p,oldVC)]
const invokeStep=invoke([aa,bb,ccc,tt],[lt(i,l),...ent(aa,bb,ccc,tt,i)],stepWitness(i,aa,bb,ccc,tt),[oldA,oldB,oldC,oldT],['hyp','hyp','hyp','hyp','hyp'],spec(j,every([aa,bb,ccc,tt],impl(lt(j,l),...ent(aa,bb,ccc,tt,j),stepWitness(j,aa,bb,ccc,tt))),i))
const oldInv=invoke([aa,bb,ccc,tt,vv,ww,xx],[...ent(aa,bb,ccc,tt,i),FF(aa,p,vv),FF(bb,p,ww),FF(ccc,p,xx)],inv(vv,ww,xx,tt),[oldA,oldB,oldC,oldT,oldVA,oldVB,oldVC],[],mp(le(i,l),'hyp',weaken(i,l,'hyp')))
const rec=(a,b,v,w)=>invoke([u1,u2],[FF(a,p,u1),FF(b,p,u2)],eq(u1,add(u2,b)),[v,w],['hyp','hyp'],apply('scope_factorization_factfac_quotient_rec',[p,a,b]))
const carryProof=apply('scope_kummer_carry_graph',[n,k,d,nxtA,nxtB,nxtC,rA,rB,rC,bit])
const nextValA=change(t=>FF(t,p,V),a,nxtA,sameEntry(ac,as,s(i),a,nxtA),'hyp'),nextValB=change(t=>FF(t,p,W),b,nxtB,sameEntry(bc,bs,s(i),b,nxtB),'hyp'),nextValC=change(t=>FF(t,p,X),c,nxtC,sameEntry(cc,cs,s(i),c,nxtC),'hyp')
const algebra=apply('scope_kummer_telescope_algebra',[V0,W0,X0,oldVA,oldVB,oldVC,V,W,X,nxtA,nxtB,nxtC,oldT,bit],[oldInv,rec(oldA,nxtA,oldVA,V),rec(oldB,nxtB,oldVB,W),rec(oldC,nxtC,oldVC,X),carryProof])
const end=have(FF(nxtA,p,V),nextValA,have(FF(nxtB,p,W),nextValB,have(FF(nxtC,p,X),nextValC,change(t=>inv(V,W,X,t),add(oldT,bit),t,sameEntry(tc,ts,s(i),add(oldT,bit),t),algebra))))
const fromStep=obtainAll([nxtA,nxtB,nxtC,bit,d,rA,rB,rC],conj(...stepParts(i,oldA,oldB,oldC,oldT,nxtA,nxtB,nxtC,bit,d,rA,rB,rC)),invokeStep,unpack(stepParts(i,oldA,oldB,oldC,oldT,nxtA,nxtB,nxtC,bit,d,rA,rB,rC),'hyp',end))
const step= intro(gens([a,b,c,t,V,W,X],intros(7,obtain(oldA,oldEntries[0],readEntry(ac,as,i),obtain(oldB,oldEntries[1],readEntry(bc,bs,i),obtain(oldC,oldEntries[2],readEntry(cc,cs,i),obtain(oldT,oldEntries[3],readEntry(tc,ts,i),readFactFac(oldA,p,oldVA,readFactFac(oldB,p,oldVB,readFactFac(oldC,p,oldVC,fromStep))))))))))
const terminal=invoke([a,b,c,t,V,W,X],[...ent(a,b,c,t,l),FF(a,p,V),FF(b,p,W),FF(c,p,X)],inv(V,W,X,t),[0,0,0,h,va,vb,vc],[],mp(le(l,l),spec(j,at(j),l),refl(l)))
const zval=v=>apply('scope_factorization_factfac_zero',[p,v])
const done=readFactFac(0,p,va,readFactFac(0,p,vb,readFactFac(0,p,vc,via(add(add(add(vc,V0),W0),h),rw(vc,0,zval(vc)),add(add(X0,va),vb),terminal,rw(va,0,zval(va),rw(vb,0,zval(vb)))))))
lemma('scope_kummer_valuation_carry_trace',[p,n,k,l,h,V0,W0,X0,ac,as,bc,bs,cc,cs,tc,ts],[Pr(p),FF(n,p,V0),FF(k,p,W0),FF(sum,p,X0),...ent(n,k,sum,0,0),...ent(0,0,0,h,l),traceStep],eq(add(add(V0,W0),h),X0),have(all(i,at(i)),induct(i,base,step),done))
// Complete scalar Kummer claim over the explicit finite computation graph.
const [coeff,expo,factN,factK,factS,prodExp,mv,mw,mz]=vars('choose valuation factorialN factorialK factorialSum prodVal m1 m2 m3')
const chooseG=Choose(sum,k,coeff), chooseP=choosePos(sum,k,coeff,['witness',n,'ring'],'hyp')
const facCoef=Fac(coeff,p,expo), prod=mul(coeff,factN), fullProd=mul(prod,factK)
const productFac=apply('nat_add_choose_mul_factorial_mul_factorial',[n,k,coeff,factN,factK,factS])
const facMul=(a,b,e,f,g,ha,hb)=>invoke([mv,mw,mz],[Fac(mul(a,b),p,mv),Fac(a,p,mw),Fac(b,p,mz)],eq(mv,add(mw,mz)),[e,f,g],[],apply('scope_factorization_mul_nonzero',[p,a,b],[ha,hb]))
const rawProduct=Fac(fullProd,p,X0),rawProd=change(q=>Fac(q,p,X0),factS,fullProd,sym(productFac),'hyp')
const pairExp=facMul(coeff,factN,prodExp,expo,V0,nonzero(coeff,chooseP),factNz(n,factN))
const totalExp=facMul(prod,factK,X0,prodExp,W0,nonzero(prod,posMul(coeff,factN,chooseP,factPos(n,factN))),factNz(k,factK))
const carryTotal=apply('scope_kummer_valuation_carry_trace',[p,n,k,l,h,V0,W0,X0,ac,as,bc,bs,cc,cs,tc,ts])
const exactExp=addCan(expo,h,add(V0,W0),via(add(add(expo,V0),W0),'ring',add(prodExp,W0),rw(prodExp,add(expo,V0),pairExp),X0,sym(totalExp),sym(carryTotal)))
const withPair=obtain(prodExp,Fac(prod,p,prodExp),use('scope_factorization_total',prod,p),have(rawProduct,rawProd,exactExp))
const openFF=(t,e,f,body)=>obtain(f,and(F(t,f),Fac(f,p,e)),'hyp',unpack([F(t,f),Fac(f,p,e)],'hyp',body))
const full=readFactFac(n,p,V0,readFactFac(k,p,W0,readFactFac(sum,p,X0,openFF(n,V0,factN,openFF(k,W0,factK,openFF(sum,X0,factS,withPair))))))
lemma('scope_kummer_closed_graph',[p,n,k,l,h,coeff,expo,ac,as,bc,bs,cc,cs,tc,ts],[Pr(p),chooseG,facCoef,...ent(n,k,sum,0,0),...ent(0,0,0,h,l),traceStep],eq(expo,h),full)
const id=process.argv[2]??'scope_kummer_carry_graph',req=request(id),task=[req[0],req[1],'?']
const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2).map(x=>({reason:x.reason,path:x.path,goal:x.goal}))));if(r.ok&&r.kernel)saveResult(r,here('.work/choose-carry-count/graph-'+id))}}finally{await worker.close()}
