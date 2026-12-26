import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {BezE,EGcd} from './eisenstein-gcd-helpers.mjs'
import {CopE,LinE} from './eisenstein-coprime-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {L2,L3,L4,W2} from './eisenstein-lambda-powers.mjs'
import './eisenstein-gcd-applications.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {either} from '../tools/sequence.mjs'
const A=ecode(),B=ecode(),C=ecode(),D=ecode(),E=ecode(),U=ecode(),V=ecode(),S=ecode(),T=ecode(),G=ecode()
const em=emul,eref=X=>use('ei_eeq_refl',...flat(X)),oneR=X=>use('ei_emul_one',...flat(X))
const eqDiv=(D,A,B,h='hyp',k='hyp')=>apply('ei_ediv_right_congr',flat(D,A,B),[h,k])
const divLeft=(D,A,B,h='hyp')=>apply('ei_ediv_mul_left',flat(D,A,B),[h])
const divRight=(D,A,B,h='hyp')=>apply('ei_ediv_mul_right',flat(D,A,B),[h])
const DS=em(D,S),DT=em(D,T),DSmT=em(D,esub(S,T)),subST=esub(DS,DT)
lemma('ei_ediv_sub',flat(D,A,B),[DivE(D,A),DivE(D,B)],DivE(D,esub(A,B)),obtainAll(flat(S),eeq(DS,A),'hyp',obtainAll(flat(T),eeq(DT,B),'hyp',witnesses(flat(esub(S,T)),eTrans(DSmT,subST,esub(A,B),use('ei_emul_sub_left',...flat(D,S,T)),eSubCong(DS,A,DT,B))))))
const lin=LinE(A,B,U,V),da=em(D,A),db=em(D,B),scaledLin=LinE(da,db,U,V),dlin=em(D,lin)
const scaledTerm=(U,A)=>eTrans(em(U,em(D,A)),em(em(U,D),A),em(D,em(U,A)),eSym(em(em(U,D),A),em(U,em(D,A)),eAssoc(U,D,A)),
 eTrans(em(em(U,D),A),em(em(D,U),A),em(D,em(U,A)),eMulCong(em(U,D),em(D,U),A,A,eComm(U,D),eref(A)),eAssoc(D,U,A)))
const scaleLinEq=eTrans(scaledLin,eadd(em(D,em(U,A)),em(D,em(V,B))),D,
 eAddCong(em(U,da),em(D,em(U,A)),em(V,db),em(D,em(V,B)),scaledTerm(U,A),scaledTerm(V,B)),
 eTrans(eadd(em(D,em(U,A)),em(D,em(V,B))),dlin,D,eSym(dlin,eadd(em(D,em(U,A)),em(D,em(V,B))),use('ei_eleft_distrib',...flat(D,em(U,A),em(V,B)))),
 eTrans(dlin,em(D,eone),D,eMulCong(D,D,lin,eone,eref(D),'hyp'),oneR(D))))
lemma('ei_bezout_scale',flat(A,B,D),[CopE(A,B)],BezE(da,db,D),obtainAll(flat(U,V),eeq(lin,eone),'hyp',witnesses(flat(U,V),scaleLinEq)))
const roots=[eone,omega,W2]
export const LF=(j,A,B)=>eadd(A,em(roots[j],B))
const rootInv=[eneg(eone),omega,[i1,i1]]
const pairList=[[0,1],[0,2],[1,2]]
for(const [idx,[i,j]] of pairList.entries()){
 const Ri=roots[i],Rj=roots[j],Fi=LF(i,A,B),Fj=LF(j,A,B),delta=esub(Ri,Rj),diA=em(delta,A),diB=em(delta,B)
 const dAexpr=esub(em(Ri,Fj),em(Rj,Fi)),dBexpr=esub(Fi,Fj),inv=rootInv[idx]
 const idA='ei_factor_delta_a_'+i+j,idB='ei_factor_delta_b_'+i+j,idInv='ei_factor_delta_inv_'+i+j
 lemma(idA,flat(A,B),[],eeq(dAexpr,diA),both('ring','ring'))
 lemma(idB,flat(A,B),[],eeq(dBexpr,diB),both('ring','ring'))
 lemma(idInv,[],[],eeq(em(delta,inv),lambda),both('ring','ring'))
 const dA=eqDiv(D,dAexpr,diA,apply('ei_ediv_sub',flat(D,em(Ri,Fj),em(Rj,Fi)),[divLeft(D,Fj,Ri),divLeft(D,Fi,Rj)]),use(idA,...flat(A,B)))
 const dB=eqDiv(D,dBexpr,diB,apply('ei_ediv_sub',flat(D,Fi,Fj)),use(idB,...flat(A,B)))
 const comb=apply('ei_ediv_lin',flat(D,diA,diB,delta),['hyp','hyp',apply('ei_bezout_scale',flat(A,B,delta))])
 lemma('ei_factor_pair_common_lambda_'+i+j,flat(A,B,D),[CopE(A,B),DivE(D,Fi),DivE(D,Fj)],DivE(D,lambda),
 have(DivE(D,diA),dA,have(DivE(D,diB),dB,have(DivE(D,delta),comb,eqDiv(D,em(delta,inv),lambda,divRight(D,delta,inv),use(idInv))))))
}
const Q0=ecode(),R0=ecode(),X=ecode(),Y=ecode(),q=em(D,Q0),lambdaR=em(lambda,R0),DR=em(D,R0)
const lamEq=eeq(q,lambda),lamFreeY=neg(DivE(lambda,Y)),primeAlt=either(DivE(lambda,D),DivE(lambda,Q0))
const lamCancel=eTrans(em(lambda,DR),em(em(lambda,D),R0),em(lambda,eone),eSym(em(em(lambda,D),R0),em(lambda,DR),eAssoc(lambda,D,R0)),
 eTrans(em(em(lambda,D),R0),em(em(D,lambda),R0),em(lambda,eone),eMulCong(em(lambda,D),em(D,lambda),R0,R0,eComm(lambda,D),eref(R0)),
 eTrans(em(em(D,lambda),R0),em(D,lambdaR),em(lambda,eone),eAssoc(D,lambda,R0),eTrans(em(D,lambdaR),q,em(lambda,eone),eMulCong(D,D,lambdaR,Q0,eref(D),'hyp'),eTrans(q,lambda,em(lambda,eone),'hyp',eSym(em(lambda,eone),lambda,oneR(lambda)))))))
lemma('ei_lambda_factor_unit',flat(D,Y),[DivE(D,lambda),DivE(D,Y),lamFreeY],UnitE(D),obtainAll(flat(Q0),lamEq,'hyp',
 have(primeAlt,apply('ei_lambda_prime',flat(D,Q0),[eqDiv(lambda,lambda,q,use('ei_ediv_refl',...flat(lambda)),eSym(q,lambda))]),
 cases(UnitE(D),DivE(lambda,D),absurd(mp(DivE(lambda,Y),'hyp',apply('ei_ediv_trans',flat(lambda,D,Y)))),
 have(DivE(lambda,Q0),mp(neg(DivE(lambda,D)),'hyp','hyp'),obtainAll(flat(R0),eeq(lambdaR,Q0),'hyp',
 witnesses(flat(R0),apply('ei_domain_cancel',flat(lambda,DR,eone),[use('ei_lambda_nonzero'),lamCancel]))))))))
for(const [i,j] of pairList){
 const Fi=LF(i,A,B),Fj=LF(j,A,B)
 lemma('ei_reduced_factor_pair_coprime_'+i+j,flat(A,B,X,Y),[CopE(A,B),DivE(X,Fi),DivE(Y,Fj),neg(DivE(lambda,Y))],CopE(X,Y),
 obtainAll(flat(G),EGcd(X,Y,G),apply('ei_gcd_any',flat(X,Y)),unpack([enorm(G),DivE(G,X),DivE(G,Y),BezE(X,Y,G)],'hyp',
 have(DivE(G,Fi),apply('ei_ediv_trans',flat(G,X,Fi)),have(DivE(G,Fj),apply('ei_ediv_trans',flat(G,Y,Fj)),
 have(DivE(G,lambda),apply('ei_factor_pair_common_lambda_'+i+j,flat(A,B,G)),have(UnitE(G),apply('ei_lambda_factor_unit',flat(G,Y)),apply('ei_bezout_unit',flat(X,Y,G)))))))))
}
