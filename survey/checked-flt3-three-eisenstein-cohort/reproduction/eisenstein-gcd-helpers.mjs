import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import './eisenstein-euclid-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
const A=ecode(),B=ecode(),R=ecode(),Q=ecode(),G=ecode(),U=ecode(),V=ecode(),T=ecode(),D=ecode()
const [m,n]=vars('remnorm divnorm')
const Lin=(A,B,U,V)=>eadd(emul(U,A),emul(V,B))
export const BezE=(A,B,G)=>{const U=ecode(),V=ecode();return exists(flat(U,V),eeq(Lin(A,B,U,V),G))}
export const EGcd=(A,B,G)=>conj(enorm(G),DivE(G,A),DivE(G,B),BezE(A,B,G))
const BU=emul(G,U),BV=emul(G,V)
lemma('ei_ediv_refl',flat(A),[],DivE(A,A),witnesses(flat(eone),both('ring','ring')))
lemma('ei_ediv_zero',flat(A),[],DivE(A,ezero),witnesses(flat(ezero),both('ring','ring')))
lemma('ei_ediv_right_congr',flat(A,B,R),[DivE(A,B),eeq(B,R)],DivE(A,R),
 obtainAll(flat(Q),eeq(emul(A,Q),B),'hyp',witnesses(flat(Q),eTrans(emul(A,Q),B,R))))
const GUV=emul(G,eadd(U,V)),sumGV=eadd(BU,BV)
lemma('ei_ediv_add',flat(G,A,B),[DivE(G,A),DivE(G,B)],DivE(G,eadd(A,B)),obtainAll(flat(U),eeq(BU,A),'hyp',obtainAll(flat(V),eeq(BV,B),'hyp',
 witnesses(flat(eadd(U,V)),eTrans(GUV,sumGV,eadd(A,B),use('ei_eleft_distrib',...flat(G,U,V)),eAddCong(BU,A,BV,B))))))
lemma('ei_ediv_mul_right',flat(G,A,B),[DivE(G,A)],DivE(G,emul(A,B)),obtainAll(flat(U),eeq(BU,A),'hyp',
 witnesses(flat(emul(U,B)),eTrans(emul(G,emul(U,B)),emul(BU,B),emul(A,B),eSym(emul(BU,B),emul(G,emul(U,B)),eAssoc(G,U,B)),eMulCong(BU,A,B,B,'hyp',eRefl(B))))))
const divEq=eeq(A,eadd(emul(B,Q),R)),sum=eadd(emul(B,Q),R)
lemma('ei_ediv_euclid_step',flat(G,A,B,Q,R),[DivE(G,B),DivE(G,R),divEq],DivE(G,A),
 apply('ei_ediv_right_congr',flat(G,sum,A),[apply('ei_ediv_add',flat(G,emul(B,Q),R),[apply('ei_ediv_mul_right',flat(G,B,Q)),'hyp']),eSym(A,sum)]))
const BQ=emul(B,Q),VQ=emul(V,Q),rhs=esub(A,BQ),rEq=eeq(R,rhs)
const step1=emul(V,rhs),step2=esub(emul(V,A),emul(V,BQ)),step3=esub(emul(V,A),emul(VQ,B))
const commAssoc=eTrans(emul(V,BQ),emul(emul(V,B),Q),emul(VQ,B),eSym(emul(emul(V,B),Q),emul(V,BQ),eAssoc(V,B,Q)),
 eTrans(emul(emul(V,B),Q),emul(V,emul(B,Q)),emul(VQ,B),eAssoc(V,B,Q),
 eTrans(emul(V,emul(B,Q)),emul(V,emul(Q,B)),emul(VQ,B),eMulCong(V,V,emul(B,Q),emul(Q,B),eRefl(V),eComm(B,Q)),eSym(emul(VQ,B),emul(V,emul(Q,B)),eAssoc(V,Q,B)))))
lemma('ei_emul_sub_left',flat(A,B,R),[],eeq(emul(A,esub(B,R)),esub(emul(A,B),emul(A,R))),both('ring','ring'))
lemma('ei_eadd_sub_swap',flat(A,B,R),[],eeq(eadd(A,esub(B,R)),eadd(B,esub(A,R))),both('ring','ring'))
const leftStep=eTrans(step1,step2,step3,use('ei_emul_sub_left',...flat(V,A,BQ)),eSubCong(emul(V,A),emul(V,A),emul(V,BQ),emul(VQ,B),eRefl(emul(V,A)),commAssoc))
const oldLin=Lin(B,R,U,V),newCoeff=esub(U,VQ),newLin=Lin(A,B,V,newCoeff)
const midLin=eadd(emul(U,B),emul(V,rhs)),mid2=eadd(emul(U,B),step3)
const stepEq=eTrans(oldLin,midLin,newLin,eAddCong(emul(U,B),emul(U,B),emul(V,R),emul(V,rhs),eRefl(emul(U,B)),eMulCong(V,V,R,rhs,eRefl(V),'hyp')),
 eTrans(midLin,mid2,newLin,eAddCong(emul(U,B),emul(U,B),step1,step3,eRefl(emul(U,B)),leftStep),
 eTrans(mid2,eadd(emul(V,A),esub(emul(U,B),emul(VQ,B))),newLin,use('ei_eadd_sub_swap',...flat(emul(U,B),emul(V,A),emul(VQ,B))),eAddCong(emul(V,A),emul(V,A),esub(emul(U,B),emul(VQ,B)),emul(newCoeff,B),eRefl(emul(V,A)),eSym(emul(newCoeff,B),esub(emul(U,B),emul(VQ,B)),use('ei_esub_mul',...flat(U,VQ,B)))))))
lemma('ei_bezout_step_identity',flat(A,B,R,Q,U,V),[rEq],eeq(oldLin,newLin),stepEq)
const readR=eTrans(R,esub(sum,BQ),rhs,both('ring','ring'),eSubCong(sum,A,BQ,BQ,eSym(A,sum),eRefl(BQ)))
lemma('ei_bezout_euclid_step',flat(A,B,Q,R,G),[divEq,BezE(B,R,G)],BezE(A,B,G),have(rEq,readR,
 obtainAll(flat(U,V),eeq(oldLin,G),'hyp',witnesses(flat(V,newCoeff),eTrans(newLin,oldLin,G,eSym(oldLin,newLin,apply('ei_bezout_step_identity',flat(A,B,R,Q,U,V))),'hyp')))))
const GGoal=(A,B)=>{const G0=ecode();return exists(flat(G0),EGcd(A,B,G0))}
const P=n=>{const A0=ecode(),B0=ecode();return every(flat(A0,B0),impl(enorm(A0),enorm(B0),normG(B0,n),GGoal(A0,B0)))}
const emod=conj(enorm(Q),enorm(R),divEq,normG(R,m),lt(m,n))
const base=(k)=>have(eeq(B,ezero),apply('ei_norm_zero_imp',flat(B),['hyp',change(t=>normG(B,t),k,0,'hyp','hyp')]),witnesses(flat(A),pack('hyp',use('ei_ediv_refl',...flat(A)),apply('ei_ediv_right_congr',flat(A,ezero,B),[use('ei_ediv_zero',...flat(A)),eSym(B,ezero)]),
 witnesses(flat(eone,ezero),both('ring','ring')))))
const recursion=(k,ih)=>{
 const em=conj(enorm(Q),enorm(R),divEq,normG(R,m),lt(m,k))
 const AI=ecode(),BI=ecode();const ihProof=invoke(flat(AI,BI),[enorm(AI),enorm(BI),normG(BI,m)],GGoal(AI,BI),flat(B,R),['hyp','hyp','hyp'],ih(m,'hyp'))
 return obtainAll(flat(Q,R,m),em,apply('ei_euclidean_division',flat(A,B,k),['hyp','hyp','hyp',pos(k)]),
 unpack([enorm(Q),enorm(R),divEq,normG(R,m),lt(m,k)],'hyp',obtainAll(flat(G),EGcd(B,R,G),ihProof,
 unpack([enorm(G),DivE(G,B),DivE(G,R),BezE(B,R,G)],'hyp',witnesses(flat(G),pack('hyp',apply('ei_ediv_euclid_step',flat(G,A,B,Q,R)),'hyp',apply('ei_bezout_euclid_step',flat(A,B,Q,R,G))))))))
}
const allG=strongInduction(P,(k,ih)=>gens(flat(A,B),intros(3,cases(GGoal(A,B),eq(k,0),base(k),recursion(k,ih)))))
lemma('ei_gcd_bezout_exists',[],[],all(n,P(n)),allG)
