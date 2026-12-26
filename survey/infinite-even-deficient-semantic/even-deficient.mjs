import '../../tools/proofs.mjs';
import '../../tools/append.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,congr,lemma,apply,use,have,spec,invoke,induct,absurd,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {zero,change,ne,strict,weaken,fromEq,trans,conflict,unsucc,refl} from '../../tools/order.mjs';
import {divides as D,entry as E,either,prime as Pr} from '../../tools/sequence.mjs';
import {sameEntry,readEntry} from '../../tools/entry.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {bound,nonunitDvd} from '../../tools/prime.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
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

import {even as Even} from '../../tools/graphs.mjs';
import {mulCancel} from '../../tools/mod-cancel.mjs';
import {primeSplit} from '../../tools/prime.mjs';
import {times,plus as addLe} from '../../tools/order.mjs';
const [D0,Q0,H0,Z0,TM]=vars('divisor quotient half extra modulus');
const twice=p=>mul(2,p);
const possible=(p,d)=>either(eq(d,1),either(eq(d,2),eq(d,p)));
const epEq=mulCancel(mul(H0,Q0),p,2,via(mul(mul(2,H0),Q0),'ring',mul(D0,Q0),congr(TM,mul(TM,Q0),mul(2,H0),D0,'hyp'),mul(2,p),'hyp','ring'),intro(mp(eq(0,2),ne(0,2,witness(1)),sym())));
const eDvd=witness(Q0,epEq);
const evenBadOne=mp(eq(D0,2),'hyp',via(mul(2,H0),sym(),mul(2,1),congr(TM,mul(2,TM),H0,1,'hyp'),'ring'));
const evenBadP=mp(eq(D0,twice(p)),ne(D0,twice(p),'hyp'),via(mul(2,H0),sym(),congr(TM,mul(2,TM),H0,p,'hyp')));
const evenCase=absurd(obtain(H0,eq(mul(2,H0),D0),'hyp',have(D(H0,p),eDvd,cases('bot',eq(H0,1),evenBadOne,have(eq(H0,p),nonunitDvd(p,H0,'hyp','hyp','hyp'),evenBadP)))));
const twoDvdProduct=change(t=>D(2,t),twice(p),mul(D0,Q0),sym(),witness(p,'rfl'));
const qEven=primeSplit(2,D0,Q0,use('nat_prime_two'),'hyp');
const ipEq=mulCancel(mul(D0,H0),p,2,via(mul(D0,mul(2,H0)),'ring',mul(D0,Q0),congr(TM,mul(D0,TM),mul(2,H0),Q0,'hyp'),twice(p),'hyp','ring'),intro(mp(eq(0,2),ne(0,2,witness(1)),sym())));
const oddCase=have(D(2,mul(D0,Q0)),twoDvdProduct,obtain(H0,eq(mul(2,H0),Q0),qEven,
 have(D(D0,p),witness(H0,ipEq),nonunitDvd(p,D0,'hyp','hyp','hyp'))));
lemma('scope_even_prime_proper_divisor',[p,D0],[Pr(p),lt(D0,twice(p)),D(D0,twice(p))],possible(p,D0),
 intros(2,obtain(Q0,eq(mul(D0,Q0),twice(p)),'hyp',cases(eq(D0,p),D(2,D0),evenCase,oddCase))));
const [J0,Y0,X0]=vars('prefix index previous value next');
const Inv2=(i,x)=>conj(imp(le(i,1),eq(x,0)),imp(le(i,2),le(x,1)),imp(le(i,p),le(x,3)),le(x,add(p,3)));
const G2=i=>all(Y0,impl(le(i,twice(p)),E(A,B,i,Y0),Inv2(i,Y0)));
const zbase=change(v=>Inv2(0,v),0,Y0,sym(),pack(intro('rfl'),intro(zero(1)),intro(zero(3)),zero(add(p,3))));
const base2=gen(Y0,intros(2,have(eq(Y0,0),sameEntry(A,B,0,Y0,0),zbase)));
const getStep=invoke([j,u,w],[lt(j,twice(p)),E(A,B,j,u),E(A,B,s(j),w)],SelStep(twice(p),j,u,w),[i,X0,Y0]);
const oldInv=invoke([u],[le(i,twice(p)),E(A,B,i,u)],Inv2(i,u),[X0],[weaken(i,twice(p),'hyp'),'hyp']);
const hsInv=[imp(le(i,1),eq(X0,0)),imp(le(i,2),le(X0,1)),imp(le(i,p),le(X0,3)),le(X0,add(p,3))];
const passOld=(k,prop)=>intro(mp(le(i,k),'hyp',weaken(i,k,'hyp')));
const skip2=change(v=>Inv2(s(i),v),X0,Y0,sym(),pack(passOld(1),passOld(2),passOld(p),'hyp'));
const boundP3=(a)=>witness(p,'ring'); // 3 <= p+3
const bound1ToP=trans(1,3,add(p,3),witness(2),boundP3(3));
const impossibleSmall=(k,j)=>intro(absurd(conflict(k,j,'hyp',refl(j)))); // for j+1 = k, direct specialized below
const yEq=(j,lo)=>via(add(X0,i),'hyp',add(lo,i),congr(TM,add(TM,i),X0,lo,'hyp'),add(lo,j),congr(TM,add(lo,TM),i,j,'hyp'),'ring');
const oneH=mp(le(i,1),'hyp',fromEq(i,1,'hyp'));
const oneY=via(add(X0,i),'hyp',add(0,i),congr(TM,add(TM,i),X0,0,'hyp'),i,use('zero_add',i),'hyp');
const oneInv=change(v=>Inv2(s(i),v),1,Y0,sym(),change(v=>Inv2(s(v),1),1,i,sym(),
 pack(intro(absurd(conflict(1,1,'hyp',refl(1)))),intro(refl(1)),intro(witness(2)),bound1ToP)));
const case1=have(eq(X0,0),oneH,have(eq(Y0,1),oneY,oneInv));
const twoPrev=mp(le(i,2),'hyp',fromEq(i,2,'hyp'));
const twoBound=change(t=>le(t,3),add(X0,2),Y0,
 via(add(X0,i),congr(TM,add(X0,TM),2,i,sym()),sym()),
 convert(add(X0,2),3,add(X0,2),add(1,2),addLe(X0,1,2,2,twoPrev,refl(2)),'rfl','ring'));
const twoInv=change(v=>Inv2(s(v),Y0),2,i,sym(),pack(
 intro(absurd(conflict(2,1,'hyp',witness(1)))),intro(absurd(conflict(2,2,'hyp',refl(2)))),intro('hyp'),trans(Y0,3,add(p,3),'hyp',boundP3(3))));
const case2=have(le(Y0,3),twoBound,twoInv);
const pPrev=mp(le(i,p),'hyp',fromEq(i,p,'hyp'));
const pBound=change(t=>le(t,add(p,3)),add(X0,p),Y0,
 via(add(X0,i),congr(TM,add(X0,TM),p,i,sym()),sym()),
 convert(add(X0,p),add(p,3),add(X0,p),add(3,p),addLe(X0,3,p,p,pPrev,refl(p)),'rfl','ring'));
const pvImpossible=k=>intro(absurd(conflict(p,k,'hyp',trans(k,3,p,witness(3-k),weaken(3,p,'hyp')))));
const pInv=change(v=>Inv2(s(v),Y0),p,i,sym(),pack(pvImpossible(1),pvImpossible(2),intro(absurd(conflict(p,p,'hyp',refl(p)))),'hyp'));
const caseP=have(le(Y0,add(p,3)),pBound,pInv);
const possibleI=apply('scope_even_prime_proper_divisor',[p,i],['hyp','hyp','hyp']);
const take2=unpack([lt(0,i),D(i,twice(p)),eq(Y0,add(X0,i))],mp(neg(eq(Y0,X0)),'hyp'),
 have(possible(p,i),possibleI,cases(Inv2(s(i),Y0),eq(i,1),case1,cases(Inv2(s(i),Y0),eq(i,2),case2,have(eq(i,p),mp(neg(eq(i,2)),mp(neg(eq(i,1)),'hyp')),caseP)))));
const step2=gen(Y0,intros(2,have(lt(i,twice(p)),'hyp',obtain(X0,E(A,B,i,X0),readEntry(A,B,i),
 unpack(hsInv,oldInv,have(SelStep(twice(p),i,X0,Y0),getStep,cases(Inv2(s(i),Y0),eq(Y0,X0),skip2,take2)))))));
lemma('scope_even_prime_prefix_bound',[p,A,B],[Pr(p),lt(3,p),E(A,B,0,0),rule(twice(p),A,B,SelStep)],all(i,G2(i)),induct(i,base2,step2));
const B2=add(p,3);
lemma('scope_even_prime_sum_bound',[p,t],[Pr(p),lt(3,p),Trace(twice(p),t,SelStep)],le(t,B2),
 obtainAll([A,B],conj(E(A,B,0,0),rule(twice(p),A,B,SelStep),E(A,B,twice(p),t)),'hyp',
 unpack([E(A,B,0,0),rule(twice(p),A,B,SelStep),E(A,B,twice(p),t)],'hyp',
 right(imp(le(twice(p),p),le(t,3)),right(imp(le(twice(p),2),le(t,1)),right(imp(le(twice(p),1),eq(t,0)),invoke([u],[le(twice(p),twice(p)),E(A,B,twice(p),u)],Inv2(twice(p),u),[t],[refl(twice(p)),'hyp'],spec(i,G2(i),twice(p),apply('scope_even_prime_prefix_bound',[p,A,B])))))))));
const Deficient=n=>{const t=v('sum');return ex(t,and(Trace(n,t,AllStep),lt(t,n)))};
const sumLt=convert(s(B2),twice(p),add(s(3),p),add(p,p),plus(s(3),p,p,p,'hyp',refl(p)), 'ring','ring');
lemma('scope_even_prime_deficient',[p],[Pr(p),lt(3,p)],Deficient(twice(p)),obtain(T0,Trace(twice(p),T0,AllStep),use('scope_divsum_total',twice(p)),
 witness(T0,both('hyp',leLt(T0,B2,twice(p),apply('scope_even_prime_sum_bound',[p,T0],['hyp','hyp',apply('scope_all_to_sel',[twice(p),T0])]),sumLt)))));
const [TH,PP]=vars('threshold larger prime'),thresh=add(TH,4);
const gtp=ltLe(TH,thresh,PP,witness(3),'hyp'),gt3=ltLe(3,thresh,PP,witness(TH,'ring'),'hyp');
const gt2p=ltLe(TH,PP,twice(PP),gtp,convert(PP,twice(PP),mul(1,PP),twice(PP),times(1,2,PP,PP,witness(1),refl(PP)),sym(use('one_mul',PP)),'rfl'));
const EvInf=all(TH,ex(PP,conj(lt(TH,PP),Even(PP),Deficient(PP))));
lemma('scope_inf_even_deficient',[],[],EvInf,gen(TH,obtain(PP,and(le(thresh,PP),Pr(PP)),use('nat_exists_infinite_primes',thresh),
 unpack([le(thresh,PP),Pr(PP)],'hyp',witness(twice(PP),pack(gt2p,witness(PP,'ring'),apply('scope_even_prime_deficient',[PP],['hyp',gt3])))))));
const F=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
const ids=['scope_divsum_total','scope_inf_even_deficient','beta_append'];
lemma('scope_inf_even_deficient_bundle',[],[],conj(...ids.map(F)),pack(...ids.map(x=>use(x))));
const proof=request('scope_inf_even_deficient_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
if(process.env.DUMP){console.log(JSON.stringify(proof[2].slice(0,1)));console.log(JSON.stringify(proof[2][1]?.[103]).slice(0,350));process.exit(0)}
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/weird-subsets164/even-deficient-receipt');console.log('retained audited Replay',installReplayArtifacts(r,'.work/weird-subsets164/even-deficient-receipt'));console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}