import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {L2,L3,L4,L6,W2} from './eisenstein-lambda-powers.mjs'
import {LF} from './eisenstein-factor-pair-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CopE} from './eisenstein-coprime-helpers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import './eisenstein-lambda-graph.mjs'
import './eisenstein-lambda-factor-reduce.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {ne} from '../tools/order.mjs'
const A=ecode(),B=ecode(),C=ecode(),U=ecode(),R=ecode(),X=ecode(),Y=ecode(),Z=ecode(),D=ecode(),Q=ecode(),T=ecode(),S=ecode(),em=emul
const eref=X=>use('ei_eeq_refl',...flat(X)),F0=LF(0,A,B),F1=LF(1,A,B),F2=LF(2,A,B),lamY=em(lambda,Y),lamZ=em(lambda,Z),YZ=em(Y,Z),pF=em(F0,em(F1,F2)),pY=em(F0,YZ),UR=em(U,R),UQ=em(U,Q)
const c0=em(L2,D),F0X=em(L4,X)
const eqC0=MulG(L2,D,C),eF0=MulG(L4,X,F0),eF1=MulG(lambda,Y,F1),eF2=MulG(lambda,Z,F2)
lemma('ei_lambda2_nonzero',[],[],eNonzero(L2),intro(mp(eq(0,3),ne(0,3,witness(2)),via(ieq(L2[1],i0)[1],'ring',ieq(L2[1],i0)[2],right(ieq(L2[0],i0)),'ring'))))
lemma('ei_lambda4_nonzero',[],[],eNonzero(L4),intro(mp(eq(0,9),ne(0,9,witness(8)),via(ieq(L4[0],i0)[1],'ring',ieq(L4[0],i0)[2],left(ieq(L4[1],i0)),'ring'))))
const ef12=eTrans(em(F1,F2),em(lamY,lamZ),em(L2,YZ),eMulCong(F1,lamY,F2,lamZ,eSym(lamY,F1),eSym(lamZ,F2)),
 eTrans(em(lamY,lamZ),em(em(lambda,lambda),YZ),em(L2,YZ),use('ei_emul_interchange',...flat(lambda,Y,lambda,Z)),eMulCong(em(lambda,lambda),L2,YZ,YZ,use('ei_lambda_square'),eref(YZ))))
const pLeft=eTrans(em(L2,pY),em(F0,em(L2,YZ)),pF,
 eTrans(em(L2,pY),em(em(L2,F0),YZ),em(F0,em(L2,YZ)),eSym(em(em(L2,F0),YZ),em(L2,pY),eAssoc(L2,F0,YZ)),eTrans(em(em(L2,F0),YZ),em(em(F0,L2),YZ),em(F0,em(L2,YZ)),eMulCong(em(L2,F0),em(F0,L2),YZ,YZ,eComm(L2,F0),eref(YZ)),eAssoc(F0,L2,YZ))),
 eMulCong(F0,F0,em(L2,YZ),em(F1,F2),eref(F0),eSym(em(F1,F2),em(L2,YZ),ef12)))
const Rcube=apply('ei_cube_graph_mul_read',flat(L2,D,C,L6,Q,R),['hyp',use('ei_lambda2_cube_graph_const'),'hyp','hyp'])
const u6=em(L6,UQ),rright=em(L2,em(L4,UQ))
const rightEq=eTrans(UR,em(U,em(L6,Q)),rright,eMulCong(U,U,R,em(L6,Q),eref(U),eSym(em(L6,Q),R,Rcube)),
 eTrans(em(U,em(L6,Q)),em(L6,em(U,Q)),rright,eTrans(em(U,em(L6,Q)),em(em(U,L6),Q),em(L6,em(U,Q)),eSym(em(em(U,L6),Q),em(U,em(L6,Q)),eAssoc(U,L6,Q)),
 eTrans(em(em(U,L6),Q),em(em(L6,U),Q),em(L6,em(U,Q)),eMulCong(em(U,L6),em(L6,U),Q,Q,eComm(U,L6),eref(Q)),eAssoc(L6,U,Q))),
 eTrans(u6,em(em(L2,L4),UQ),rright,eMulCong(L6,em(L2,L4),UQ,UQ,eSym(em(L2,L4),L6,eTrans(em(L2,L4),em(L4,L2),L6,eComm(L2,L4),use('ei_lambda_four_two_const'))),eref(UQ)),eAssoc(L2,L4,UQ))))
const eqLeftRight=eTrans(em(L2,pY),pF,rright,pLeft,eTrans(pF,UR,rright,'hyp',rightEq))
lemma('ei_factor_lambda_reduce_equation',flat(A,B,C,U,R,Y,Z,D,Q),[eF1,eF2,eqC0,CubeG(C,R),CubeG(D,Q),eeq(pF,UR)],eeq(pY,em(L4,UQ)),
 apply('ei_domain_cancel',flat(L2,pY,em(L4,UQ)),[use('ei_lambda2_nonzero'),eqLeftRight]))
const pXYZ=em(X,YZ),eq4=eeq(pY,em(L4,UQ))
const redEq=eTrans(em(L4,pXYZ),em(F0,YZ),em(L4,UQ),eTrans(em(L4,pXYZ),em(em(L4,X),YZ),em(F0,YZ),eSym(em(em(L4,X),YZ),em(L4,pXYZ),eAssoc(L4,X,YZ)),eMulCong(em(L4,X),F0,YZ,YZ,'hyp',eref(YZ))),'hyp')
lemma('ei_factor_lambda_cancel_four',flat(A,B,U,X,Y,Z,Q),[eF0,eq4],eeq(pXYZ,UQ),apply('ei_domain_cancel',flat(L4,pXYZ,UQ),[use('ei_lambda4_nonzero'),redEq]))
const state=conj(eF0,eF1,eF2,eqC0,CubeG(D,Q),eeq(pXYZ,UQ),neg(DivE(lambda,Y)),neg(DivE(lambda,Z)))
const out=exists(flat(X,Y,Z,D,Q),state)
const takeX=obtainAll(flat(X),eF0,'hyp',witnesses(flat(X,Y,Z,D,Q),pack('hyp','hyp','hyp','hyp','hyp',
 apply('ei_factor_lambda_cancel_four',flat(A,B,U,X,Y,Z,Q)),'hyp','hyp')))
const final=have(eq4,apply('ei_factor_lambda_reduce_equation',flat(A,B,C,U,R,Y,Z,D,Q)),
 have(DivE(L4,pY),witnesses(flat(UQ),eSym(pY,em(L4,UQ))),
 have(neg(DivE(lambda,YZ)),apply('ei_lambda_no_div_product',flat(Y,Z)),
 have(DivE(L4,F0),apply('ei_lambda_cancel_div_4',flat(F0,YZ)),takeX))))
lemma('ei_factor_lambda_full_reduction',flat(A,B,C,U,R),[DivE(L2,F0),neg(DivE(lambda,B)),DivE(L2,C),CubeG(C,R),eeq(pF,UR)],out,
 have(DivE(lambda,F1),apply('ei_factor_lambda_div_1',flat(A,B)),have(DivE(lambda,F2),apply('ei_factor_lambda_div_2',flat(A,B)),
 obtainAll(flat(Y),eF1,'hyp',obtainAll(flat(Z),eF2,'hyp',obtainAll(flat(D),eqC0,'hyp',
 have(neg(DivE(lambda,Y)),apply('ei_factor_lambda_quotient_free_1',flat(A,B,Y)),have(neg(DivE(lambda,Z)),apply('ei_factor_lambda_quotient_free_2',flat(A,B,Z)),
 obtainAll(flat(Q),and(enorm(Q),CubeG(D,Q)),apply('ei_cube_graph_total',flat(D)),unpack([enorm(Q),CubeG(D,Q)],'hyp',final))))))))))
