import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,prev,leLt,succLe,strict,ne,posSucc,change,trans,fromEq,ltLe,weaken,notLe,notLt,conflict,unsucc,eqLE,posPred} from '../tools/order.mjs'
import {power as P,modEq as M,remainder as R,quotient as Q,division as D,sub as Sub,coprime as C} from '../tools/graphs.mjs'
import {prime as Pr,divides as dvd,entry} from '../tools/sequence.mjs'
import {pos,factor} from '../tools/divisibility.mjs'
import {strongInduction,withPrime} from '../tools/prime-divisors.mjs'
import {withDivisor} from '../tools/prime-factors.mjs'
import {primeNz,bound,nonunit} from '../tools/prime.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {sumPower,zeroPower} from '../tools/power.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {flipC,moveC} from '../tools/coprime.mjs'
import {readR,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {tabulate,tabulated,valid,readValid} from '../tools/tabulate.mjs'
import {mapsInto,maps,injective,inj,surjective,preimage} from '../tools/finite.mjs'
import {commonOne,selfDvd,dvdZero} from '../tools/euclid.mjs'
import {subEq,subZero} from '../tools/truncated.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [m,a,n,k,d,r,q,p,t,u,w,x,y,z,i,j,b,c,A,B]=vars('m a n k d r q p t u w x y z i j b c A B');
const Per=(m,a,k)=>{const v1=v('powerValue');return ex(v1,and(P(a,k,v1),M(m,v1,1)))};
const openPer=(m,a,k,z,body,proof='hyp')=>obtain(z,and(P(a,k,z),M(m,z,1)),proof,unpack([P(a,k,z),M(m,z,1)],'hyp',body));
const per0=(m,a)=>witness(1,both(use('power_start',a),use('nat_mod_eq_refl',m,1)));
lemma('lucas_period_add',[m,a,k,n],[Per(m,a,k),Per(m,a,n)],Per(m,a,add(k,n)),openPer(m,a,k,x,openPer(m,a,n,y,witness(mul(x,y),both(sumPower(a,k,n,x,y),changeM(m,mul(x,y),1,mul(x,y),mul(1,1),apply('nat_mod_eq_mul',[m,x,1,y,1]),'ring','ring'))))));
const sumEq=samePower(a,add(k,n),mul(x,y),z,sumPower(a,k,n,x,y),'hyp');const prodMod=change(v=>M(m,v,1),z,mul(x,y),sym(sumEq),'hyp');const mulVal=changeM(m,mul(x,y),y,mul(x,y),mul(1,y),apply('nat_mod_eq_mul_right',[m,x,1,y]),'ring','ring');
lemma('lucas_period_cancel',[m,a,k,n],[Per(m,a,k),Per(m,a,add(k,n))],Per(m,a,n),openPer(m,a,k,x,openPer(m,a,add(k,n),z,readPower(a,n,y,witness(y,both('hyp',mtrans(m,y,mul(x,y),1,msym(m,mul(x,y),y,mulVal),prodMod)))))));
lemma('lucas_period_mult',[m,a,d],[Per(m,a,d)],all(k,Per(m,a,mul(d,k))),induct(k,change(t=>Per(m,a,t),0,mul(d,0),'ring',per0(m,a)),change(t=>Per(m,a,t),add(mul(d,k),d),mul(d,s(k)),'ring',apply('lucas_period_add',[m,a,mul(d,k),d]))));
const multPeriod=(m,a,d,k,h='hyp')=>invoke([p],[],Per(m,a,mul(d,p)),[k],[],apply('lucas_period_mult',[m,a,d],[h]));
const least=(m,a,d)=>{const j=v('smaller');return every([j],impl(lt(0,j),lt(j,d),neg(Per(m,a,j))))};
const leastProp=(m,a,n)=>{const d=v('order');return exists([d],conj(lt(0,d),le(d,n),Per(m,a,d),least(m,a,d)))};
const strongProp=n=>impl(lt(0,n),Per(m,a,n),leastProp(m,a,n));
const strongStep=(x,ih)=>{const small=ex(k,conj(lt(0,k),lt(k,x),Per(m,a,k)));const take=obtain(k,conj(lt(0,k),lt(k,x),Per(m,a,k)),'hyp',unpack([lt(0,k),lt(k,x),Per(m,a,k)],'hyp',obtain(d,conj(lt(0,d),le(d,k),Per(m,a,d),least(m,a,d)),ap(ih(k,'hyp'),[lt(0,k),'hyp'],[Per(m,a,k),'hyp']),unpack([lt(0,d),le(d,k),Per(m,a,d),least(m,a,d)],'hyp',witness(d,pack('hyp',trans(d,k,x,'hyp',weaken(k,x)),'hyp','hyp'))))));const skip=witness(x,pack('hyp',refl(x),'hyp',gen(j,intros(3,mp(small,'hyp',witness(j,pack('hyp','hyp','hyp')))))));return intros(2,cases(leastProp(m,a,x),small,take,skip))};
lemma('lucas_least_period',[m,a],[],all(n,strongProp(n)),strongInduction(strongProp,strongStep));
const getLeast=(m,a,n,h,per)=>ap(use('lucas_least_period',m,a,n),[lt(0,n),h],[Per(m,a,n),per]);
const leastDiv=(m,a,d,n)=>{const e=eq(add(mul(d,q),r),n),go=change(t=>Per(m,a,t),n,add(mul(d,q),r),sym(),'hyp'),red=apply('lucas_period_cancel',[m,a,mul(d,q),r],[multPeriod(m,a,d,q),go]);const noRem=invoke([p],[lt(0,p),lt(p,d)],neg(Per(m,a,p)),[r],[pos(r),'hyp']);return obtainAll([q,r],D(n,d,q,r),apply('division_total',[n,d]),unpack([lt(r,d),e],'hyp',cases(dvd(d,n),eq(r,0),witness(q,via(add(mul(d,q),r),rw(r,0,'hyp'),'hyp')),absurd(mp(Per(m,a,r),noRem,red)))))};
lemma('lucas_min_period_divides',[m,a,d,n],[lt(0,d),Per(m,a,d),least(m,a,d),Per(m,a,n)],dvd(d,n),leastDiv(m,a,d,n));
const NotReduced=(m,a,N)=>{const q=v('prime'),k=v('quot'),z=v('power');return every([q,k,z],impl(Pr(q),dvd(q,N),Q(N,q,k),P(a,k,z),neg(M(m,z,1))))};
const reduced=(m,a,N,q,k,z,pr,dv,qu,pw)=>{const [p,t,w]=vars('primeArg quotArg powArg');return invoke([p,t,w],[Pr(p),dvd(p,N),Q(N,p,t),P(a,t,w)],neg(M(m,w,1)),[q,k,z],[pr,dv,qu,pw])};
function nPrimeDrop(m,a,n,k,d){
  const minDvd=apply('lucas_min_period_divides',[m,a,d,n]);
  const dLess=leLt(d,k,n,'hyp','hyp');
  const tNon=intro(mp(eq(d,n),ne(d,n,dLess),via(mul(d,t),sym(rw(t,1,'hyp')),'hyp')));
  const eqN=eq(mul(q,mul(d,u)),n);
  const prodEq=via(mul(d,t),via(mul(d,mul(q,u)),'ring',rw(mul(q,u),t,'hyp')),'hyp');
  // prodEq above is oriented via an explicit multiplication congruence.
  const nEq=via(mul(d,mul(q,u)),'ring',mul(d,t),rw(mul(q,u),t,'hyp'),'hyp');
  const qDv=witness(mul(d,u),'hyp');
  const qQuot=apply('division_quotient',[n,q,mul(d,u),0],[both(apply('nat_prime_pos',[q]),via(mul(q,mul(d,u)),'ring','hyp'))]);
  const impossible=openPer(m,a,mul(d,u),z,mp(M(m,z,1),reduced(m,a,n,q,mul(d,u),z,'hyp',qDv,qQuot,'hyp')),multPeriod(m,a,d,u));
  const badFactor=factor(q,t,u,have(eqN,nEq,impossible));
  return factor(d,n,t,withPrime(t,q,badFactor,tNon),minDvd);
}
lemma('lucas_no_small_period',[m,a,n,k],[Per(m,a,n),NotReduced(m,a,n),lt(0,k),lt(k,n)],neg(Per(m,a,k)),
  intro(obtain(d,conj(lt(0,d),le(d,k),Per(m,a,d),least(m,a,d)),getLeast(m,a,k,'hyp','hyp'),unpack([lt(0,d),le(d,k),Per(m,a,d),least(m,a,d)],'hyp',nPrimeDrop(m,a,n,k,d)))));
const sumEqual=(m,a,n,k,x,y,z)=>samePower(a,n,mul(x,y),z,change(t=>P(a,t,mul(x,y)),add(k,d),n,'hyp',sumPower(a,k,d,x,y)),'hyp');
const powerC=gap(d,k,n,openPer(m,a,n,z,readPower(a,d,y,have(eq(mul(x,y),z),sumEqual(m,a,n,k,x,y,z),
  flipC(x,m,apply('nat_coprime_of_mul_mod_eq_one',[y,x,m],[change(t=>M(m,t,1),z,mul(x,y),sym(),'hyp')]))))));
lemma('lucas_power_coprime',[m,a,n,k,x],[Per(m,a,n),le(k,n),P(a,k,x)],C(m,x),powerC);
function forbidden(m,a,n,i,j,x,y){
  const pEq=eq(mul(x,w),y);
  const diffNZ=intro(mp(eq(i,j),ne(i,j,'hyp'),via(add(i,d),sym(rw(d,0,'hyp')),'hyp')));
  const diffLt=leLt(d,j,n,witness(i,via(add(i,d),'ring','hyp')),'hyp');
  const noPer=apply('lucas_no_small_period',[m,a,n,d],['hyp','hyp',pos(d,diffNZ),diffLt]);
  const mProd=changeM(m,mul(x,w),mul(x,1),y,x,msym(m,x,y,'hyp'),sym(),'ring');
  const per= witness(w,both('hyp',apply('mod_eq_cancel_coprime',[m,w,1,x],[apply('lucas_power_coprime',[m,a,n,i,x],['hyp',weaken(i,n),'hyp']),mProd])));
  return gap(d,i,j,readPower(a,d,w,have(pEq,samePower(a,j,mul(x,w),y,change(t=>P(a,t,mul(x,w)),add(i,d),j,'hyp',sumPower(a,i,d,x,w)),'hyp'),mp(Per(m,a,d),noPer,per))),weaken(i,j));
}
lemma('lucas_power_injective',[m,a,n,i,j,x,y],[Per(m,a,n),NotReduced(m,a,n),lt(i,n),lt(j,n),P(a,i,x),P(a,j,y),M(m,x,y)],eq(i,j),cases(eq(i,j),eq(i,j),'hyp',cases(eq(i,j),lt(i,j),absurd(forbidden(m,a,n,i,j,x,y)),absurd(have(lt(j,i),strict(j,i,notLt(i,j),intro(mp(eq(i,j),'hyp',sym()))),have(M(m,y,x),msym(m,x,y),forbidden(m,a,n,j,i,y,x)))))));
// A table of n powers in the n nonzero residue positions of m=n+1.
const Rel=(m,a,n)=>(i,r)=>{const x=v('power');return exists([x],conj(P(a,i,x),M(m,x,s(r)),lt(r,n),C(m,s(r))))};
const rel=Rel(m,a,n);tabulate('lucas_table',[m,a,n],rel);
const relAt=(i,r,z,body)=>obtain(z,conj(P(a,i,z),M(m,z,s(r)),lt(r,n),C(m,s(r))),readValid(rel,A,B,n,i,r),unpack([P(a,i,z),M(m,z,s(r)),lt(r,n),C(m,s(r))],'hyp',body));
const pEq=eq(m,s(n));const tablePrem=[pEq,lt(0,n),Per(m,a,n),NotReduced(m,a,n)];
const mPos=change(t=>lt(0,t),s(n),m,sym(),posSucc(n));
const mOneLt=change(t=>lt(1,t),s(n),m,sym(),succLe(1,n,'hyp'));
const mNotOne=intro(mp(eq(1,m),ne(1,m,mOneLt),sym()));
const nonzeroR=intro(mp(eq(m,1),mNotOne,commonOne(m,r,m,selfDvd(m),change(t=>dvd(m,t),0,r,sym(),dvdZero(m)))));
const rLt=remBound(z,m,r,mPos),rC=flipC(r,m,moveC(m,z,r,msym(m,r,z,sameRemainder(z,m,r)),flipC(m,z,apply('lucas_power_coprime',[m,a,n,i,z],['hyp',weaken(i,n),'hyp']))));
const idxBound=unsucc(s(b),n,change(t=>lt(s(b),t),m,s(n),'hyp',change(t=>lt(t,m),r,s(b),'hyp','hyp')));
const tableEntry=witness(b,witness(z,pack('hyp',change(t=>M(m,z,t),r,s(b),'hyp',msym(m,r,z,sameRemainder(z,m,r))),idxBound,change(t=>C(m,t),r,s(b),'hyp','hyp'))));
const missing=gen(i,intro(readPower(a,i,z,readR(z,m,r,have(C(m,r),rC,have(lt(r,m),rLt,have(neg(eq(r,0)),nonzeroR,obtain(b,eq(r,s(b)),prev(r),tableEntry))))))));
const bounds=gens([i,b],intros(2,relAt(i,b,z,'hyp'))),injs=gens([i,j,b],intros(4,relAt(i,b,x,relAt(j,b,y,apply('lucas_power_injective',[m,a,n,i,j,x,y],['hyp','hyp','hyp','hyp','hyp','hyp',mtrans(m,x,s(b),y,'hyp',msym(m,y,s(b)))])))));
const surj=apply('finite_injective_surjective',[A,B,n],[bounds,injs]);
const mGe2=mOneLt;
const targetIndex=v("targetIndex");
const dNZ=intro(mp(eq(0,d),ne(0,d,ltLe(0,2,d,posSucc(1),'hyp')),sym()));
const dIdx=unsucc(s(targetIndex),n,change(t=>lt(s(targetIndex),t),m,s(n),'hyp',change(t=>lt(t,m),d,s(targetIndex),'hyp','hyp')));
const dDvd=change(t=>dvd(d,t),d,s(targetIndex),'hyp',selfDvd(d));
const contradictD=mp(eq(d,1),nonunit(d,'hyp'),commonOne(m,s(targetIndex),d,'hyp',dDvd));
const counter=withDivisor(m,d,obtain(targetIndex,eq(d,s(targetIndex)),prev(d,dNZ),obtain(i,and(lt(i,n),entry(A,B,i,targetIndex)),preimage(A,B,n,n,targetIndex,dIdx,surj),unpack([lt(i,n),entry(A,B,i,targetIndex)],'hyp',relAt(i,targetIndex,z,contradictD)))),mGe2);
lemma('lucas_prime_of_period_test',[m,a,n],tablePrem,Pr(m),['dne',intro(obtainAll([A,B],valid(rel,A,B,n),tabulated('lucas_table',[m,a,n],rel,n,missing),counter))]);
const proof=request(process.argv[3]||'lucas_prime_of_period_test'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);if(process.env.LUCAS_DUMP){const fs=await import('node:fs');fs.writeFileSync(process.env.LUCAS_DUMP,JSON.stringify(proof));process.exit(0)}const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({reason,path,goal})=>({reason,path,goal}))).slice(0,6000));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
