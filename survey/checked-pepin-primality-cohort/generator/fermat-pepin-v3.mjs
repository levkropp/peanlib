import './prime-cyclic-lucas-helpers.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {division as D,remainder as R,quotient as Q,modEq as M,power as P,sub as Sub} from '../tools/graphs.mjs'
import {divides as dvd,prime as Pr} from '../tools/sequence.mjs'
import {pos,forward,factor} from '../tools/divisibility.mjs'
import {primeNu,primeSplit,bound} from '../tools/prime.mjs'
import {powPos} from '../tools/fact.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {sumPower,peelPower,setPower,nextPower,stepPower} from '../tools/power.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {subEq} from '../tools/truncated.mjs'
import {NotReduced} from './prime-cyclic-lucas-helpers.mjs'
import {Per} from './prime-cyclic-period-helpers.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [n,u,N,k,V,X,p,z,q,y,r]=vars('index innerPower fermatMinusOne innerPredec half FermatPower prime value quotient smaller t')
const m=s(N),sq=x=>mul(x,x),nz=x=>neg(eq(x,0))
const nzFromPos=(x,H)=>intro(mp(eq(0,x),ne(0,x,H),sym()))
const prop=i=>{const Z=v('powerOut');return all(Z,impl(P(2,i,Z),dvd(p,Z),eq(p,2)))}
const noOne=apply('nat_prime_not_dvd_one',[p])
const base=gen(z,intros(2,absurd(mp(dvd(p,1),noOne,change(t=>dvd(p,t),z,1,apply('power_at_zero',[2,z]),'hyp')))))
const pTwo=eqLE(p,2,apply('dvd_le',[p,2],['hyp',nzFromPos(2,witness(1))]),bound(p))
const step=gen(z,intros(2,peelPower(2,u,z,y,have(dvd(p,mul(y,2)),change(t=>dvd(p,t),z,mul(y,2),'hyp','hyp'),
 cases(eq(p,2),dvd(p,y),invoke([r],[P(2,u,r),dvd(p,r)],eq(p,2),[y]),have(dvd(p,2),primeSplit(p,y,2),pTwo))))))
lemma('pepin_prime_div_two_power',[p],[Pr(p)],all(u,prop(u)),induct(u,base,step))
const pos2=(n,z,H='hyp')=>powPos(2,n,z,witness(1),H)
const twoV=nextPower(2,k,V,N,'hyp',setPower(2,u,s(k),N,via(add(1,k),sym(subEq(u,1,k,pos2(n,u))),'ring'),'hyp'))
// explicit exponent split k+1, and N=2*V (multiplication commuted).
const vEq=via(mul(V,2),twoV,'ring')
lemma('pepin_half_value',[n,u,k,V,N],[P(2,n,u),Sub(u,1,k),P(2,k,V),P(2,u,N)],eq(N,mul(2,V)),vEq)
const nLarge=change(t=>le(2,t),mul(2,V),N,sym(),change(t=>le(t,mul(2,V)),mul(2,1),2,'ring',times(2,2,1,V,refl(2),pos(V))))
const N1=ltLe(1,2,N,witness(0),nLarge)
lemma('pepin_minus_square',[N],[lt(1,N)],M(s(N),sq(N),1),
 obtain(r,eq(N,s(r)),posPred(N,leLt(0,1,N,zero(1),'hyp')),witnesses([0,r],rw(N,s(r),'hyp','ring'))))
const period=witness(sq(X),both(setPower(3,add(V,V),N,sq(X),via(mul(2,V),'ring',sym()),sumPower(3,V,V,X,X,'hyp','hyp')),
 mtrans(m,sq(X),sq(N),1,apply('nat_mod_eq_mul',[m,X,N,X,N]),apply('pepin_minus_square',[N],[N1]))))
const primeDiv=invoke([r],[P(2,u,r),dvd(p,r)],eq(p,2),[N],['hyp','hyp'],spec(k,prop(k),u,apply('pepin_prime_div_two_power',[p])))
const q2=change(t=>Q(N,t,q),p,2,primeDiv,'hyp')
const qV=apply('division_quotient',[N,2,V,0],[both(witness(1),via(mul(2,V),'ring',sym()))])
const qEq=apply('quotient_unique',[N,2,q,V],[q2,qV])
const xEq=samePower(3,V,z,X,setPower(3,q,V,z,qEq,'hyp'),'hyp')
const contradiction=mp(eq(1,N),ne(1,N,N1),sym(apply('nat_mod_eq_eq_of_lt_of_lt',[m,N,1],
 [mtrans(m,N,X,1,msym(m,X,N,'hyp'),change(t=>M(m,t,1),z,X,xEq,'hyp')),refl(m),succLe(1,N,weaken(1,N,N1))])))
const unreduced=gens([p,q,z],intros(4,intro(contradiction)))
lemma('pepin_general',[u,V,N,X],[P(2,u,N),eq(N,mul(2,V)),nz(V),P(3,V,X),M(m,X,N)],Pr(m),
 apply('lucas_prime_of_period_test',[m,3,N],['rfl',leLt(0,1,N,zero(1),N1),period,unreduced]))
lemma('pepin_index',[n,u,k,V,N,X],[P(2,n,u),Sub(u,1,k),P(2,k,V),P(2,u,N),P(3,V,X),M(m,X,N)],Pr(m),
 apply('pepin_general',[u,V,N,X],['hyp',apply('pepin_half_value',[n,u,k,V,N]),nzFromPos(V,pos2(k,V)),'hyp','hyp']))
const quotientProof=obtain(k,Sub(u,1,k),use('sub_total',u,1),readPower(2,k,V,
 have(eq(N,mul(2,V)),apply('pepin_half_value',[n,u,k,V,N]),have(Q(N,2,V),qV,have(eq(q,V),apply('quotient_unique',[N,2,q,V]),
 apply('pepin_index',[n,u,k,V,N,X],['hyp','hyp','hyp','hyp',setPower(3,q,V,X,'hyp','hyp'),'hyp']))))))
lemma('pepin_half_quotient',[n,u,N,q,X],[P(2,n,u),P(2,u,N),Q(N,2,q),P(3,q,X),M(m,X,N)],Pr(m),quotientProof)
const sels=['pepin_index','pepin_half_quotient'];lemma('scope_pepin',[],[],conj(...sels.map(n=>{const e=entries.get(n);return every(e.xs,impl(...e.hs,e.goal))})),pack(...sels.map(n=>use(n))))
const proof=request(process.argv[3]??'scope_pepin'),task=['pa',proof[1],'?'];if(process.argv.includes('--dump')){console.log(JSON.stringify(proof));process.exit(0)}
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const start=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-start,r.kernel)}}finally{await worker.close()}
