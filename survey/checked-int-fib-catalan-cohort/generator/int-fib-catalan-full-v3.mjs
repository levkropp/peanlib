import './int-fib-catalan-matrix-lemmas.mjs';import './fib-cassini-graph-lemma.mjs';
import {ra,rm,rs,rn,rq,rz,nat,zt,zs,za,zm,zsub,zp,det,polyLeft,polyRight,l1,t1} from './int-fib-catalan-signed-ring.mjs';
import {vars,s,add,mul,eq,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,pack,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs';
import {fib as F,even as E} from '../tools/graphs.mjs';import {fibSum,sameFib} from '../tools/fibonacci.mjs';import {addition} from '../tools/fib-add.mjs';import {prover,saveResult} from '../tools/prover.mjs';
const [p,q,r,sx,a,b,c,d,u,v,w,z,aa,bb,cc,dd,ee,ff,gg,hh]=vars('p q r s a b c d u v w z aa bb cc dd ee ff gg hh');
const L=(a,b,c,d)=>rs(rm(a,d),rm(b,c)),T=(a,b,c,d)=>rs(rs(rm(b,d),rm(b,c)),rm(a,c)),H=(u,v,w,z)=>rs(rs(rm(v,z),rm(u,w)),rm(u,z));
const NP=(a,b)=>[nat(a),nat(b)],comb=(a,b,u,v)=>[[add(mul(a,v),mul(b,u)),mul(a,u)],nat(add(mul(a,u),mul(b,v)))];const I=nat(1),NI=rn(I);
const X=NP(a,b),Y=NP(c,d),U=NP(u,v),V=NP(w,z),PC=comb(a,b,u,v),QC=comb(c,d,w,z),LL=L(...X,...Y),TT=T(...X,...Y),HH=H(...U,...V),GG=L(...U,...V);
// Stock-small natural matrix identities are transported from their zero-stripped forms to the actual signed-pair formula.
lemma('cata_matrix_l',[a,b,c,d,u,v,w,z],[],rz(L(...PC,...QC),l1(LL,TT,HH,GG)),zp(L(...PC,...QC),l1(LL,TT,HH,GG),use('scope_catalan_graph_l1',a,b,c,d,u,v,w,z)));
lemma('cata_matrix_t',[a,b,c,d,u,v,w,z],[],rz(T(...PC,...QC),t1(LL,TT,HH,GG)),zp(T(...PC,...QC),t1(LL,TT,HH,GG),use('scope_catalan_graph_t1',a,b,c,d,u,v,w,z)));
lemma('cata_matrix_det',[a,b,c,d],[],rz(det(LL,TT),rm(det(...X),det(...Y))),zp(det(LL,TT),rm(det(...X),det(...Y)),use('scope_catalan_graph_det',a,b,c,d)));
// Natural F pair addition, with first coordinate written as a difference to avoid truncated subtraction.
const nPair=(p,a,b)=>[F(p,a),F(s(p),b)];const Psum=add(p,r),D0=mul(a,u),D1=mul(b,v),D2=mul(a,v),D3=mul(b,u),Bsum=add(D0,D1),next=add(D2,mul(b,add(u,v))),Asum=add(D2,D3),Pcomb=comb(a,b,u,v);
const pairAdd=addition(p,r,a,b,u,v,'hyp','hyp','hyp','hyp'),second=sameFib(s(Psum),bb,Bsum,'hyp',left(F(s(s(Psum)),next),pairAdd)),third=fibSum(Psum,aa,bb,next,'hyp','hyp',right(F(s(Psum),Bsum),pairAdd));
const firstNat=mp(eq(add(add(aa,D0),D1),add(Asum,D1)),use('add_right_cancel',add(aa,D0),Asum,D1),via(add(aa,Bsum),'ring',add(aa,bb),rw(Bsum,bb,sym(second)),next,sym(third),'ring'));
const pairProof=both(zp(nat(aa),Pcomb[0],firstNat),zp(nat(bb),Pcomb[1],second));
lemma('cata_fib_pair_add',[p,r,a,b,u,v,aa,bb],[...nPair(p,a,b),...nPair(r,u,v),...nPair(Psum,aa,bb)],and(rz(nat(aa),Pcomb[0]),rz(nat(bb),Pcomb[1])),pairProof);
const zLcong=(A,B,C,D,AA,BB,CC,DD,ha,hb,hc,hd)=>zsub(rm(A,D),rm(AA,DD),rm(B,C),rm(BB,CC),zm(A,AA,D,DD,ha,hd),zm(B,BB,C,CC,hb,hc));
const zTcong=(A,B,C,D,AA,BB,CC,DD,ha,hb,hc,hd)=>zsub(rs(rm(B,D),rm(B,C)),rs(rm(BB,DD),rm(BB,CC)),rm(A,C),rm(AA,CC),zsub(rm(B,D),rm(BB,DD),rm(B,C),rm(BB,CC),zm(B,BB,D,DD,hb,hd),zm(B,BB,C,CC,hb,hc)),zm(A,AA,C,CC,ha,hc));
const XA=NP(aa,bb),YA=NP(cc,dd),LA=L(...XA,...YA),TA=T(...XA,...YA),Lc=l1(LL,TT,HH,GG),Tc=t1(LL,TT,HH,GG);
const pa=apply('cata_fib_pair_add',[p,r,a,b,u,v,aa,bb]),qa=apply('cata_fib_pair_add',[q,sx,c,d,w,z,cc,dd]);const ha=left(rz(nat(bb),PC[1]),pa),hb=right(rz(nat(aa),PC[0]),pa),hc=left(rz(nat(dd),QC[1]),qa),hd=right(rz(nat(cc),QC[0]),qa);
const lawL=zt(LA,L(...PC,...QC),Lc,zLcong(...XA,...YA,...PC,...QC,ha,hb,hc,hd),use('cata_matrix_l',a,b,c,d,u,v,w,z));
const lawT=zt(TA,T(...PC,...QC),Tc,zTcong(...XA,...YA,...PC,...QC,ha,hb,hc,hd),use('cata_matrix_t',a,b,c,d,u,v,w,z));
const lawArgs=[p,q,r,sx,a,b,c,d,u,v,w,z,aa,bb,cc,dd],lawPrem=[...nPair(p,a,b),...nPair(q,c,d),...nPair(r,u,v),...nPair(sx,w,z),...nPair(add(p,r),aa,bb),...nPair(add(q,sx),cc,dd)];
lemma('cata_signed_det_graph_add',lawArgs,lawPrem,and(rz(LA,Lc),rz(TA,Tc)),both(lawL,lawT));
// Actual PA signed determinant graph at x, a, x+a, x+2a. No natural-only domain restriction.
const XB=NP(ee,ff),YB=NP(gg,hh),LB=L(...XB,...YB),TB=T(...XB,...YB),L2=ra(rm(Lc,HH),rm(Tc,GG)),L2a=ra(rm(LA,HH),rm(TA,GG)),lhs=rs(rq(LA),rm(LL,LB)),lhsC=polyLeft(LL,TT,HH,GG),rhs=polyRight(LL,TT,HH,GG),dett=det(LL,TT),sqg=rq(GG);
const law1=apply('cata_signed_det_graph_add',lawArgs),law2=apply('cata_signed_det_graph_add',[add(p,r),add(q,sx),r,sx,aa,bb,cc,dd,u,v,w,z,ee,ff,gg,hh]),eLA=left(rz(TA,Tc),law1),eTA=right(rz(LA,Lc),law1),eLB=zt(LB,L2a,L2,left(rz(TB,t1(LA,TA,HH,GG)),law2),za(rm(LA,HH),rm(Lc,HH),rm(TA,GG),rm(Tc,GG),zm(LA,Lc,HH,HH,eLA,'ring'),zm(TA,Tc,GG,GG,eTA,'ring')));
const result=zt(lhs,lhsC,rhs,zsub(rq(LA),rq(Lc),rm(LL,LB),rm(LL,L2),zm(LA,Lc,LA,Lc,eLA,eLA),zm(LL,LL,LB,L2,'ring',eLB)),use('cata_poly_general',...LL,...TT,...HH,...GG));
const fibDet=(n,a,b,even)=>{const e=eq(mul(b,b),add(add(mul(a,b),mul(a,a)),1)),o=eq(add(mul(b,b),1),add(mul(a,b),mul(a,a))),h=use('scope_fib_cassini',n,a,b),H=mp(F(n,a),h),K=mp(F(s(n),b),H);return even?zp(det(nat(a),nat(b)),I,mp(E(n),left(imp(neg(E(n)),o),K))):zp(det(nat(a),nat(b)),NI,mp(neg(E(n)),right(imp(E(n),e),K)))};
const signR=(pe,qe)=>{const A=pe?I:NI,B=qe?I:NI,C=pe===qe?I:NI,dd=rm(det(...X),det(...Y)),D=rm(A,B),zD=zt(dett,dd,C,use('cata_matrix_det',a,b,c,d),zt(dd,D,C,zm(det(...X),A,det(...Y),B,fibDet(p,a,b,pe),fibDet(q,c,d,qe)),zp(D,C)));const signResult=pe===qe?sqg:rn(sqg);return zt(lhs,rhs,signResult,'hyp',zt(rhs,rm(C,sqg),signResult,zm(dett,C,sqg,sqg,zD,'ring'),zp(rm(C,sqg),signResult)))};
const finalGoal=conj(imp(E(p),imp(E(q),rz(lhs,sqg))),imp(E(p),imp(neg(E(q)),rz(lhs,rn(sqg)))),imp(neg(E(p)),imp(E(q),rz(lhs,rn(sqg)))),imp(neg(E(p)),imp(neg(E(q)),rz(lhs,sqg))));
const allArgs=[...lawArgs,ee,ff,gg,hh],allPrem=[...lawPrem,...nPair(add(add(p,r),r),ee,ff),...nPair(add(add(q,sx),sx),gg,hh)];
lemma('scope_catalan_full_signed_graph',allArgs,allPrem,finalGoal,have(rz(lhs,rhs),result,pack(intros(2,signR(true,true)),intros(2,signR(true,false)),intros(2,signR(false,true)),intros(2,signR(false,false)))));
const proof=request(process.argv[3]||'scope_catalan_full_signed_graph'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({reason,path,goal})=>({reason,path,goal}))).slice(0,6000));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
