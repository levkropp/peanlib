import {minFac} from '../../survey/minfac-graph-gateway/minfac-helpers.mjs';
import fs from 'node:fs';
import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,lower} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../tools/order.mjs';
import {remainder as R,modEq as M,power as P,sub as Sub} from '../../tools/graphs.mjs';
import {divides as D,prime as Pr,entry as E} from '../../tools/sequence.mjs';
import {withPrime} from '../../tools/prime-divisors.mjs';
import {dividesThrough} from '../../tools/euclid.mjs';
import {pos,forward,dvdLE} from '../../tools/divisibility.mjs';
import {bound,nonzero} from '../../tools/prime.mjs';
import {stepPower,onePower} from '../../tools/power.mjs';
import {samePower} from '../../tools/recursion.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [q,m,d,k,e,N,a,b,p,r,u,w,H,K,M0,D0,E0,N0,Q0,H0,T0,I0]=vars('primeFactor mersenne shift exponent powBefore powFull factorA factorB primeTemp residue firstOutput secondOutput halfPower indIndex modInput shiftInput powInput fullInput qTemplate halfTemplate otherTemplate idxTemplate');
const A=(a,b)=>add(mul(2,a),mul(3,b)),B=(a,b)=>add(a,mul(2,b));
const Step=(q,a,b,x,y)=>and(M(q,A(a,b),x),M(q,B(a,b),y));
const Bound=(q,x,y)=>and(lt(x,q),lt(y,q));
const rule=(q,A,B,C,D,n)=>{const [i,a,b,x,y]=vars('step index real imag nextReal nextImag');return every([i,a,b,x,y],impl(lt(i,n),E(A,B,i,a),E(C,D,i,b),E(A,B,s(i),x),E(C,D,s(i),y),and(Bound(q,x,y),Step(q,a,b,x,y))))};
const Trace=(q,n,x,y)=>{const [A,B,C,D]=vars('real code stride imaginary code stride');return exists([A,B,C,D],conj(E(A,B,0,1),E(C,D,0,0),rule(q,A,B,C,D,n),E(A,B,n,x),E(C,D,n,y)))};
const LRule=(m,shift,A,B,k)=>{const [i,x,y]=vars('lucas index value step');return every([i,x],impl(lt(i,k),E(A,B,i,x),ex(y,and(R(add(mul(x,x),shift),m,y),E(A,B,s(i),y)))))};
const LTrace=(m,shift,k,z)=>{const [v,A,B]=vars('lucas initial code stride');return exists([v,A,B],conj(R(4,m,v),E(A,B,0,v),LRule(m,shift,A,B,k),E(A,B,k,z)))};
const Per=(q,k)=>Trace(q,k,1,0);
const tooSmall=(q,n)=>{const t=v('short period');return all(t,impl(lt(0,t),lt(t,n),neg(Per(q,t))))};
const halfF=every([Q0,M0,D0,K,E0],impl(Pr(Q0),lt(2,Q0),D(Q0,M0),le(2,M0),Sub(M0,2,D0),P(2,K,E0),LTrace(M0,D0,K,0),and(Per(Q0,mul(4,E0)),neg(Per(Q0,mul(2,E0))))));
const orderF=every([Q0,K,H0,N0],impl(lt(1,Q0),P(2,K,H0),P(2,s(K),N0),Per(Q0,N0),neg(Per(Q0,H0)),tooSmall(Q0,N0)));
const cardF=every([Q0,N0],impl(lt(1,Q0),tooSmall(Q0,N0),le(N0,mul(Q0,Q0))));
for(const [id,f] of [['half',halfF],['order',orderF],['cardinality',cardF]])if(fs.existsSync('.work/lucas-lehmer-pa151/'+id+'/task.json')){
 let t=JSON.parse(fs.readFileSync('.work/lucas-lehmer-pa151/'+id+'/task.json','utf8'))[1];
 if(id==='order')while(t[0]==='and')t=t[2];
 if(JSON.stringify(t)!==JSON.stringify(lower(f)))throw Error(id+' actual receipt does not match reconstructed premise');
}
const split=exists([a,b],conj(lt(a,m),lt(b,m),eq(mul(a,b),m)));
const splitP=forward(neg(Pr(m)),split,apply('nat_not_prime_iff_exists_mul_eq',[m],['hyp']));
const small=(a,b)=>{let p=v('small prime');return ex(p,conj(Pr(p),D(p,m),le(mul(p,p),m)))};
const notOne=(a,b,eqP)=>intro(mp(eq(b,m),ne(b,m,'hyp'),via(mul(a,b),rw(a,1,'hyp','ring'),eqP)));
const nz=(a,b,eqP)=>intro(mp(eq(m,0),nonzero(m,weaken(1,m,'hyp')),via(mul(a,b),sym(eqP),rw(a,0,'hyp','ring'))));
const primeLift=(a,b,leAB,eqP)=>withPrime(a,q,
  witness(q,pack('hyp',dividesThrough(q,a,m,'hyp',witness(b,eqP)),trans(mul(q,q),mul(a,a),m,
    times(q,a,q,a,dvdLE(q,a,'hyp',nz(a,b,eqP)),dvdLE(q,a,'hyp',nz(a,b,eqP))),
    trans(mul(a,a),mul(a,b),m,times(a,a,a,b,refl(a),leAB),fromEq(mul(a,b),m,eqP))))),notOne(a,b,eqP));
lemma('ll_composite_small_prime',[m],[lt(1,m),neg(Pr(m))],small(a,b),
 obtainAll([a,b],conj(lt(a,m),lt(b,m),eq(mul(a,b),m)),splitP,
  unpack([lt(a,m),lt(b,m),eq(mul(a,b),m)],'hyp',cases(small(a,b),le(a,b),primeLift(a,b,'hyp','hyp'),primeLift(b,a,weaken(b,a,notLe(a,b)),via(mul(a,b),'ring','hyp'))))));
const P4=change(v=>P(2,2,v),mul(2,2),4,'ring',apply('power_at_two',[2]));
const Nge4=apply('power_mono_exponent',[2,2,s(s(k)),4,N],[posSucc(1),succLe(1,s(k),succLe(0,k,zero(k))),P4,'hyp']);
const Mge3=unsucc(3,m,change(v=>le(4,v),N,s(m),via(add(m,1),sym('hyp'),'ring'),Nge4));
const Mgt1=trans(2,3,m,witness(1,'ring'),Mge3);
const smallPrime=apply('ll_composite_small_prime',[m],[Mgt1,'hyp']);
const divFull=apply('power_dvd_of_le',[2,1,s(s(k)),2,N],[succLe(0,s(k),zero(s(k))),onePower(2),'hyp']);
const divM1=change(v=>D(2,v),N,add(m,1),sym('hyp'),divFull);
const noQ2=intro(mp(eq(1,2),ne(1,2,witness(0,'ring')),sym(apply('dvd_one',[2],[apply('dvd_remove_left',[2,m,1],[change(v=>D(v,m),q,2,sym('hyp'),'hyp'),divM1])]))));
const qGT2=strict(2,q,bound(q),noQ2);
const priorHalf=invoke([Q0,M0,D0,K,E0],[Pr(Q0),lt(2,Q0),D(Q0,M0),le(2,M0),Sub(M0,2,D0),P(2,K,E0),LTrace(M0,D0,K,0)],and(Per(Q0,mul(4,E0)),neg(Per(Q0,mul(2,E0)))),[q,m,d,k,e],['hyp',qGT2,'hyp',Mgt1,'hyp','hyp','hyp'],'hyp');
const hPow=change(v=>P(2,s(k),v),mul(e,2),mul(2,e),'ring',stepPower(2,k,e,'hyp'));
const nPow=change(v=>P(2,s(s(k)),v),mul(mul(2,e),2),mul(4,e),'ring',stepPower(2,s(k),mul(2,e),hPow));
const N4=samePower(2,s(s(k)),mul(4,e),N,nPow,'hyp');
const nonHalf=right(Per(q,mul(4,e)),priorHalf);
const wholePer=change(v=>Per(q,v),mul(4,e),N,N4,left(neg(Per(q,mul(2,e))),priorHalf));
const qGT1=ltLe(1,2,q,refl(2),weaken(2,q,qGT2));
const order=invoke([Q0,K,H0,N0],[lt(1,Q0),P(2,K,H0),P(2,s(K),N0),Per(Q0,N0),neg(Per(Q0,H0))],tooSmall(Q0,N0),[q,s(k),mul(2,e),N],[qGT1,hPow,'hyp',wholePer,nonHalf],'hyp');
const card=invoke([Q0,N0],[lt(1,Q0),tooSmall(Q0,N0)],le(N0,mul(Q0,Q0)),[q,N],[qGT1,order],'hyp');
const notM1=intro(mp(lt(1,1),use('lt_irrefl',1),change(v=>lt(1,v),m,1,'hyp',Mgt1)));
const minPr=invoke([Q0],[minFac(m,Q0)],Pr(Q0),[q],['hyp'],apply('scope_minfac_prime',[m],[notM1]));
const minDvd=invoke([Q0],[minFac(m,Q0)],D(Q0,m),[q],['hyp'],use('scope_minfac_dvd',m));
const goal=every([k,e,N,m,d,q],impl(P(2,k,e),P(2,s(s(k)),N),eq(add(m,1),N),Sub(m,2,d),LTrace(m,d,k,0),minFac(m,q),and(Per(q,N),tooSmall(q,N))));
lemma('scope_lucas_lehmer_minimal_order',[],[halfF,orderF],goal,gens([k,e,N,m,d,q],intros(6,have(Pr(q),minPr,have(D(q,m),minDvd,both(wholePer,order))))));
const proof=request('scope_lucas_lehmer_minimal_order'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);
const worker=prover([]);try{if(process.env.TRIAL){let t=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(t.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,12).map(({reason,path,goal})=>({reason,path:path.slice(-14),node:JSON.stringify(path.reduce((v,i)=>v?.[i],proof)).slice(0,200),goal:JSON.stringify(goal).slice(0,180)}))}))));process.exitCode=t.results.every(r=>r.ok)?0:1}else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!r.ok){console.log(r.trial?.issues?.slice(0,6));process.exitCode=1}else{saveResult(r,'.work/lucas-order-semantic156/terminal');console.log('checked',r.evidence.sha256.task)}}}finally{await worker.close()}
