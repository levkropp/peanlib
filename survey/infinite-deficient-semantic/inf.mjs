import '../../tools/proofs.mjs';
import '../../tools/append.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,congr,lemma,apply,use,have,spec,invoke,induct,absurd,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {zero,change,ne,strict,weaken,fromEq,trans,conflict,unsucc,refl} from '../../tools/order.mjs';
import {divides as D,entry as E,either,prime as Pr} from '../../tools/sequence.mjs';
import {sameEntry,readEntry} from '../../tools/entry.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {bound,nonunitDvd} from '../../tools/prime.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [n,t,A,B,i,x,y]=vars('n t A B i x y');
const Proper=(n,i)=>and(lt(0,i),D(i,n));
const SelStep=(n,i,x,y)=>either(eq(y,x),conj(lt(0,i),D(i,n),eq(y,add(x,i))));
const AllStep=(n,i,x,y)=>and(imp(Proper(n,i),eq(y,add(x,i))),imp(neg(Proper(n,i)),eq(y,x)));
const rule=(n,A,B,Step)=>{const [i,x,y]=vars('i x y');return every([i,x,y],impl(lt(i,n),E(A,B,i,x),E(A,B,s(i),y),Step(n,i,x,y)))};
const Trace=(n,t,Step)=>{const [A,B]=vars('code stride');return exists([A,B],conj(E(A,B,0,0),rule(n,A,B,Step),E(A,B,n,t)))};
const Pseudo=n=>and(lt(0,n),Trace(n,n,SelStep));
const Abundant=n=>{const t=v('abundancy sum');return ex(t,and(Trace(n,t,AllStep),lt(n,t)))};
const Weird=n=>and(Abundant(n),neg(Pseudo(n)));
const Perfect=n=>and(lt(0,n),Trace(n,n,AllStep));
const [p,j,u,w]=vars('prime i old value');
// Selection trace of every complete deterministic proper-divisor trace.
const stepYes=unpack([lt(0,i),D(i,n)],'hyp',pack('hyp','hyp',mp(Proper(n,i),left(imp(neg(Proper(n,i)),eq(y,x)),'hyp'))));
const stepNo=absurd(mp(eq(y,x),'hyp',mp(neg(Proper(n,i)),right(imp(Proper(n,i),eq(y,add(x,i))),'hyp'))));
const allAt=invoke([j,u,w],[lt(j,n),E(A,B,j,u),E(A,B,s(j),w)],AllStep(n,j,u,w),[i,x,y]);
const stepProof=gens([i,x,y],intros(3,have(AllStep(n,i,x,y),allAt,intro(cases(conj(lt(0,i),D(i,n),eq(y,add(x,i))),Proper(n,i),stepYes,stepNo)))));
lemma('scope_all_to_sel_rule',[n,A,B],[rule(n,A,B,AllStep)],rule(n,A,B,SelStep),stepProof);
lemma('scope_all_to_sel',[n,t],[Trace(n,t,AllStep)],Trace(n,t,SelStep),
 obtainAll([A,B],conj(E(A,B,0,0),rule(n,A,B,AllStep),E(A,B,n,t)),'hyp',
 unpack([E(A,B,0,0),rule(n,A,B,AllStep),E(A,B,n,t)],'hyp',witnesses([A,B],pack('hyp',apply('scope_all_to_sel_rule',[n,A,B]),'hyp')))));
lemma('scope_perfect_pseudoperfect',[n],[Perfect(n)],Pseudo(n),both(left(Trace(n,n,AllStep)),apply('scope_all_to_sel',[n,n],[right(lt(0,n))])));
const Inv=(i,x)=>and(le(x,1),imp(le(i,1),eq(x,0)));
const goal=i=>all(y,impl(le(i,p),E(A,B,i,y),Inv(i,y)));
const base=gen(y,intros(2,have(eq(y,0),sameEntry(A,B,0,y,0,'hyp','hyp'),both(change(v=>le(v,1),0,y,sym(),zero(1)),intro('hyp')))));
const iLt=lt(i,p), iLe=weaken(i,p,'hyp');
const stepClaim=invoke([j,u,w],[lt(j,p),E(A,B,j,u),E(A,B,s(j),w)],SelStep(p,j,u,w),[i,x,y],['hyp','hyp','hyp']);
const keep=change(v=>Inv(s(i),v),x,y,sym(),both('hyp',intro(mp(le(i,1), 'hyp',weaken(i,1,'hyp')))));
const iEqOne=['dne',intro(mp(eq(i,p),ne(i,p,'hyp'),nonunitDvd(p,i,'hyp','hyp','hyp')))];
const xEqZero=mp(le(i,1),'hyp',fromEq(i,1,'hyp'));
const yOne=via(add(x,i),'hyp',add(0,i),congr(v,add(v,i),x,0,'hyp'),i,use('zero_add',i),'hyp');
const selected=unpack([lt(0,i),D(i,p),eq(y,add(x,i))],mp(neg(eq(y,x)),'hyp','hyp'),
 have(eq(i,1),iEqOne,have(eq(x,0),xEqZero,have(eq(y,1),yOne,both(fromEq(y,1,'hyp'),intro(absurd(conflict(1,1,change(v=>le(s(v),1),i,1,'hyp','hyp'),refl(1)))))))));
const advance=gen(y,intros(2,have(iLt,'hyp',obtain(x,E(A,B,i,x),readEntry(A,B,i),
 unpack([le(x,1),imp(le(i,1),eq(x,0))],invoke([u],[le(i,p),E(A,B,i,u)],Inv(i,u),[x],[iLe,'hyp']),have(SelStep(p,i,x,y),stepClaim,cases(Inv(s(i),y),eq(y,x),keep,selected)))))));
lemma('scope_prime_subset_prefix',[p,A,B],[Pr(p),E(A,B,0,0),rule(p,A,B,SelStep)],all(i,goal(i)),induct(i,base,advance));
lemma('scope_prime_subset_bound',[p,t],[Pr(p),Trace(p,t,SelStep)],le(t,1),obtainAll([A,B],conj(E(A,B,0,0),rule(p,A,B,SelStep),E(A,B,p,t)),'hyp',unpack([E(A,B,0,0),rule(p,A,B,SelStep),E(A,B,p,t)],'hyp',left(imp(le(p,1),eq(t,0)),invoke([u],[le(p,p),E(A,B,p,u)],Inv(p,u),[t],[refl(p),'hyp'],spec(i,goal(i),p,apply('scope_prime_subset_prefix',[p,A,B])))))));
lemma('scope_prime_not_pseudo',[p],[Pr(p)],neg(Pseudo(p)),intro(conflict(1,p,bound(p),apply('scope_prime_subset_bound',[p,p],[ 'hyp',right(lt(0,p))]))));
lemma('scope_prime_not_weird',[p],[Pr(p)],neg(Weird(p)),intro(obtain(t,and(Trace(p,t,AllStep),lt(p,t)),left(neg(Pseudo(p)),'hyp'),unpack([Trace(p,t,AllStep),lt(p,t)],'hyp',
 conflict(1,t,trans(2,p,t,bound(p),weaken(p,t,'hyp')),apply('scope_prime_subset_bound',[p,t],['hyp',apply('scope_all_to_sel',[p,t])]))))));

import {prefix,appendCode,copyEntry} from '../../tools/append.mjs';
import {readBack} from '../../tools/tabulate.mjs';
import {ltLe,leLt,plus,succLe,posSucc,convert} from '../../tools/order.mjs';
import {odd as Odd} from '../../tools/graphs.mjs';
const [N,K,T0,AA,BB,CC,DD,I,X,Y,J,U,W]=vars('number length total oldCode oldStride newCode newStride index value nextIndex otherIndex otherValue otherNext');
const next=(N,A,B,i,x)=>and(imp(Proper(N,i),E(A,B,s(i),add(x,i))),imp(neg(Proper(N,i)),E(A,B,s(i),x)));
const nrule=(N,A,B,k)=>{const [i,x]=vars('step index');return every([i,x],impl(lt(i,k),E(A,B,i,x),next(N,A,B,i,x)))};
const Ptrace=(N,K,T0)=>{const [A,B]=vars('partial code');return exists([A,B],conj(E(A,B,0,0),nrule(N,A,B,K),E(A,B,K,T0)))};
const startCell=both(witness(0,'ring'),witness(0,'ring'));
const initRule=gens([I,X],intros(2,absurd(conflict(I,0,'hyp',zero(I)))));
lemma('scope_divsum_partial_start',[N],[],Ptrace(N,0,0),witnesses([0,0],pack(startCell,initRule,startCell)));
for(const choose of [true,false]){
 const V=choose?add(T0,K):T0,hp=choose?Proper(N,K):neg(Proper(N,K));
 const newLast=next(N,CC,DD,K,T0);
 const lastProof=choose?both(intro('hyp'),intro(absurd(mp(Proper(N,K),'hyp','hyp')))):both(intro(absurd(mp(Proper(N,K),'hyp','hyp'))),intro('hyp'));
 const copiedEnd=copyEntry(AA,BB,CC,DD,s(K),K,T0,refl(s(K)),'hyp');
 const lx=sameEntry(CC,DD,K,T0,X,copiedEnd,change(i=>E(CC,DD,i,X),I,K,'hyp','hyp'));
 const last=change(i=>next(N,CC,DD,i,X),K,I,sym(),change(x=>next(N,CC,DD,K,x),T0,X,lx,lastProof));
 const oldCell=readBack(AA,BB,CC,DD,s(K),I,X);
 const iLt=strict(I,K,unsucc(I,K,'hyp'),'hyp');
 const oldNext=invoke([J,U],[lt(J,K),E(AA,BB,J,U)],next(N,AA,BB,J,U),[I,X],['hyp',oldCell]);
 const freshLt=succLe(s(I),K,'hyp');
 const prev=have(lt(I,K),iLt,
   have(next(N,AA,BB,I,X),oldNext,
    both(intro(copyEntry(AA,BB,CC,DD,s(K),s(I),add(X,I),freshLt,mp(Proper(N,I),left(imp(neg(Proper(N,I)),E(AA,BB,s(I),X)),'hyp')))),
         intro(copyEntry(AA,BB,CC,DD,s(K),s(I),X,freshLt,mp(neg(Proper(N,I)),right(imp(Proper(N,I),E(AA,BB,s(I),add(X,I))),'hyp')))))));
 const extension=gens([I,X],intros(2,cases(next(N,CC,DD,I,X),eq(I,K),last,prev)));
 const pf=obtainAll([AA,BB],conj(E(AA,BB,0,0),nrule(N,AA,BB,K),E(AA,BB,K,T0)),'hyp',
  unpack([E(AA,BB,0,0),nrule(N,AA,BB,K),E(AA,BB,K,T0)],'hyp',
   appendCode(AA,BB,s(K),V,CC,DD,witnesses([CC,DD],pack(copyEntry(AA,BB,CC,DD,s(K),0,0,posSucc(K),'hyp'),extension,'hyp')))));
 lemma('scope_divsum_partial_'+(choose?'add':'omit'),[N,K,T0],[Ptrace(N,K,T0),hp],Ptrace(N,s(K),V),pf);
}
const total=induct(K,witness(0,use('scope_divsum_partial_start',N)),
 obtain(T0,Ptrace(N,K,T0),'hyp',cases(ex(X,Ptrace(N,s(K),X)),Proper(N,K),witness(add(T0,K),apply('scope_divsum_partial_add',[N,K,T0])),witness(T0,apply('scope_divsum_partial_omit',[N,K,T0])))));
lemma('scope_divsum_partial_total',[N],[],all(K,ex(X,Ptrace(N,K,X))),total);
const atN=invoke([J,U],[lt(J,N),E(AA,BB,J,U)],next(N,AA,BB,J,U),[I,X]);
const takeEntry=mp(Proper(N,I),left(imp(neg(Proper(N,I)),E(AA,BB,s(I),X))));
const skipEntry=mp(neg(Proper(N,I)),right(imp(Proper(N,I),E(AA,BB,s(I),add(X,I)))));
const takeEq=intro(sameEntry(AA,BB,s(I),Y,add(X,I),'hyp',takeEntry));
const skipEq=intro(sameEntry(AA,BB,s(I),Y,X,'hyp',skipEntry));
const convertRule=gens([I,X,Y],intros(3,have(next(N,AA,BB,I,X),atN,both(takeEq,skipEq))));
lemma('scope_divsum_to_alltrace',[N,T0],[Ptrace(N,N,T0)],Trace(N,T0,AllStep),
 obtainAll([AA,BB],conj(E(AA,BB,0,0),nrule(N,AA,BB,N),E(AA,BB,N,T0)),'hyp',
  unpack([E(AA,BB,0,0),nrule(N,AA,BB,N),E(AA,BB,N,T0)],'hyp',witnesses([AA,BB],pack('hyp',convertRule,'hyp')))));
lemma('scope_divsum_total',[N],[],ex(X,Trace(N,X,AllStep)),obtain(X,Ptrace(N,N,X),
 spec(K,ex(X,Ptrace(N,K,X)),N,use('scope_divsum_partial_total',N)),witness(X,apply('scope_divsum_to_alltrace',[N,X]))));
const Deficient=n=>{const t=v('deficient total');return ex(t,and(Trace(n,t,AllStep),lt(t,n)))};
lemma('scope_prime_deficient_graph',[p],[Pr(p)],Deficient(p),
 obtain(T0,Trace(p,T0,AllStep),use('scope_divsum_total',p),witness(T0,both('hyp',leLt(T0,1,p,apply('scope_prime_subset_bound',[p,T0],['hyp',apply('scope_all_to_sel',[p,T0])]),bound(p))))));
const [M,PP]=vars('threshold prime witness');
const threshold=add(M,3);
const witnessPrime=use('nat_exists_infinite_primes',threshold);
const gtM=ltLe(M,threshold,PP,witness(2,'ring'),'hyp');
const gt2=ltLe(2,threshold,PP,witness(M,'ring'),'hyp');
const oddP=apply('nat_prime_odd_of_ne_two',[PP],['hyp',intro(mp(eq(2,PP),ne(2,PP,gt2),sym()))]);
const InfDef=all(M,ex(PP,and(lt(M,PP),Deficient(PP))));
const InfOddDef=all(M,ex(PP,conj(lt(M,PP),Odd(PP),Deficient(PP))));
for(const odd of [false,true]){
 const out=odd?InfOddDef:InfDef, id=odd?'scope_inf_odd_deficient':'scope_inf_deficient';
 const goal=odd?pack(gtM,oddP,apply('scope_prime_deficient_graph',[PP])):both(gtM,apply('scope_prime_deficient_graph',[PP]));
 lemma(id,[],[],out,gen(M,obtain(PP,and(le(threshold,PP),Pr(PP)),witnessPrime,
 unpack([le(threshold,PP),Pr(PP)],'hyp',witness(PP,goal)))));
}
const F=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
const ids=['scope_divsum_total','scope_inf_deficient','scope_inf_odd_deficient','beta_append'];
lemma('scope_inf_deficient_bundle',[],[],conj(...ids.map(F)),pack(...ids.map(x=>use(x))));
const proof=request('scope_inf_deficient_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/weird-subsets164/inf-receipt');console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}