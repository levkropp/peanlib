import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {L2,L3,L4,L6,W2} from './eisenstein-lambda-powers.mjs'
import {LF} from './eisenstein-factor-pair-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CopE} from './eisenstein-coprime-helpers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import './eisenstein-lambda-graph.mjs'
import './eisenstein-cubeunit-helpers.mjs'
import './eisenstein-unit-sign-helpers.mjs'
import './eisenstein-factorization-helpers.mjs'
import './eisenstein-reduction-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {either} from '../tools/sequence.mjs'
const A=ecode(),B=ecode(),X=ecode(),Y=ecode(),Z=ecode(),C=ecode(),XB=ecode(),YB=ecode(),ZB=ecode(),XP=ecode(),YP=ecode(),ZP=ecode(),UX=ecode(),UY=ecode(),UZ=ecode(),J=ecode(),S=ecode(),T=ecode(),em=emul
const eref=X=>use('ei_eeq_refl',...flat(X)),F0=LF(0,A,B),F1=LF(1,A,B),F2=LF(2,A,B)
const oneR=X=>use('ei_emul_one',...flat(X)),oneL=X=>eTrans(em(eone,X),em(X,eone),X,eComm(eone,X),oneR(X))
const lin0=eadd(em(omega,F1),em(W2,F2)),lin1=eadd(em(omega,Y),em(W2,Z)),linR=eneg(em(L3,X)),lamY=em(lambda,Y),lamZ=em(lambda,Z),L4X=em(L4,X)
lemma('ei_factor_linear_identity',flat(A,B),[],eeq(lin0,eneg(F0)),both('ring','ring'))
const commuteInside=(K,Y)=>eTrans(em(lambda,em(K,Y)),em(em(lambda,K),Y),em(K,em(lambda,Y)),eSym(em(em(lambda,K),Y),em(lambda,em(K,Y)),eAssoc(lambda,K,Y)),
 eTrans(em(em(lambda,K),Y),em(em(K,lambda),Y),em(K,em(lambda,Y)),eMulCong(em(lambda,K),em(K,lambda),Y,Y,eComm(lambda,K),eref(Y)),eAssoc(K,lambda,Y)))
const leftLin=eTrans(em(lambda,lin1),eadd(em(lambda,em(omega,Y)),em(lambda,em(W2,Z))),lin0,
 use('ei_eleft_distrib',...flat(lambda,em(omega,Y),em(W2,Z))),
 eTrans(eadd(em(lambda,em(omega,Y)),em(lambda,em(W2,Z))),eadd(em(omega,lamY),em(W2,lamZ)),lin0,
 eAddCong(em(lambda,em(omega,Y)),em(omega,lamY),em(lambda,em(W2,Z)),em(W2,lamZ),commuteInside(omega,Y),commuteInside(W2,Z)),
 eAddCong(em(omega,lamY),em(omega,F1),em(W2,lamZ),em(W2,F2),eMulCong(omega,omega,lamY,F1,eref(omega),'hyp'),eMulCong(W2,W2,lamZ,F2,eref(W2),'hyp'))))
const rightLin=eTrans(em(lambda,linR),eneg(em(lambda,em(L3,X))),eneg(F0),use('ei_emul_neg_right',...flat(lambda,em(L3,X))),
 eNegCong(em(lambda,em(L3,X)),F0,eTrans(em(lambda,em(L3,X)),em(em(lambda,L3),X),F0,eSym(em(em(lambda,L3),X),em(lambda,em(L3,X)),eAssoc(lambda,L3,X)),eTrans(em(em(lambda,L3),X),L4X,F0,eMulCong(em(lambda,L3),L4,X,X,use('ei_lpow_step_4'),eref(X)),'hyp'))))
lemma('ei_factor_linear_quotients',flat(A,B,X,Y,Z),[MulG(L4,X,F0),MulG(lambda,Y,F1),MulG(lambda,Z,F2)],eeq(lin1,linR),
 apply('ei_domain_cancel',flat(lambda,lin1,linR),[use('ei_lambda_nonzero'),eTrans(em(lambda,lin1),lin0,em(lambda,linR),leftLin,eTrans(lin0,eneg(F0),em(lambda,linR),use('ei_factor_linear_identity',...flat(A,B)),eSym(em(lambda,linR),eneg(F0),rightLin)))]))
lemma('ei_neg_unit',flat(UX),[UnitE(UX)],UnitE(eneg(UX)),obtainAll(flat(J),MulG(UX,J,eone),'hyp',witnesses(flat(eneg(J)),eTrans(em(eneg(UX),eneg(J)),em(UX,J),eone,both('ring','ring'),'hyp'))))
lemma('ei_cube_neg_graph',flat(A,XP),[CubeG(A,XP)],CubeG(eneg(A),eneg(XP)),obtainAll(flat(S),Cubes(A,S,XP),'hyp',unpack([MulG(A,A,S),MulG(S,A,XP)],'hyp',
 witnesses(flat(S),both(eTrans(em(eneg(A),eneg(A)),em(A,A),S,both('ring','ring'),'hyp'),eTrans(em(S,eneg(A)),eneg(em(S,A)),eneg(XP),use('ei_emul_neg_right',...flat(S,A)),eNegCong(em(S,A),XP)))))))
const U1=em(omega,UY),U2=em(W2,UZ),U0=eneg(UX),Rnew=em(L3,XP),Cnew=em(lambda,XB)
const linearU=eadd(em(U1,YP),em(U2,ZP)),rhsU=em(U0,Rnew),linYP=em(YP,UY),linZP=em(ZP,UZ),linXP=em(XP,UX)
const move=(K,Y,P,U)=>eTrans(em(K,Y),em(K,em(P,U)),em(em(K,U),P),eMulCong(K,K,Y,em(P,U),eref(K),eSym(em(P,U),Y)),
 eTrans(em(K,em(P,U)),em(em(K,P),U),em(em(K,U),P),eSym(em(em(K,P),U),em(K,em(P,U)),eAssoc(K,P,U)),use('ei_emul_rotate',...flat(K,P,U))))
const linExpand=eTrans(lin1,linearU,linearU,eAddCong(em(omega,Y),em(U1,YP),em(W2,Z),em(U2,ZP),move(omega,Y,YP,UY),move(W2,Z,ZP,UZ)),eref(linearU))
const xr=eTrans(em(L3,X),em(L3,linXP),em(UX,Rnew),eMulCong(L3,L3,X,linXP,eref(L3),eSym(linXP,X)),
 eTrans(em(L3,linXP),em(Rnew,UX),em(UX,Rnew),eSym(em(Rnew,UX),em(L3,linXP),eAssoc(L3,XP,UX)),eComm(Rnew,UX)))
const nr=eTrans(linR,eneg(em(UX,Rnew)),rhsU,eNegCong(em(L3,X),em(UX,Rnew),xr),
 eSym(rhsU,eneg(em(UX,Rnew)),eTrans(em(U0,Rnew),em(Rnew,U0),eneg(em(UX,Rnew)),eComm(U0,Rnew),
 eTrans(em(Rnew,U0),eneg(em(Rnew,UX)),eneg(em(UX,Rnew)),use('ei_emul_neg_right',...flat(Rnew,UX)),eNegCong(em(Rnew,UX),em(UX,Rnew),eComm(Rnew,UX))))))
lemma('ei_linear_units_substitute',flat(X,Y,Z,XP,YP,ZP,UX,UY,UZ),[eeq(lin1,linR),MulG(YP,UY,Y),MulG(ZP,UZ,Z),MulG(XP,UX,X)],eeq(linearU,rhsU),
 eTrans(linearU,lin1,rhsU,eSym(lin1,linearU,linExpand),eTrans(lin1,linR,rhsU,'hyp',nr)))
const eta=em(J,U2),theta=em(J,U0),YQ=eadd(YP,em(eta,ZP)),rhs=em(theta,Rnew)
const jp=em(J,em(U1,YP)),jz=em(J,em(U2,ZP))
const j1=eTrans(jp,em(em(J,U1),YP),YP,eSym(em(em(J,U1),YP),jp,eAssoc(J,U1,YP)),eTrans(em(em(J,U1),YP),em(eone,YP),YP,eMulCong(em(J,U1),eone,YP,YP,eTrans(em(J,U1),em(U1,J),eone,eComm(J,U1),'hyp'),eref(YP)),oneL(YP)))
const j2=eSym(em(eta,ZP),jz,eAssoc(J,U2,ZP))
const leftDiv=eTrans(em(J,linearU),eadd(jp,jz),YQ,use('ei_eleft_distrib',...flat(J,em(U1,YP),em(U2,ZP))),eAddCong(jp,YP,jz,em(eta,ZP),j1,j2))
const divLinear=eTrans(YQ,em(J,linearU),rhs,eSym(em(J,linearU),YQ,leftDiv),eTrans(em(J,linearU),em(J,rhsU),rhs,eMulCong(J,J,linearU,rhsU,eref(J),'hyp'),eSym(rhs,em(J,rhsU),eAssoc(J,U0,Rnew))))
lemma('ei_linear_div_unit',flat(YP,ZP,XP,UX,UY,UZ,J),[eeq(linearU,rhsU),MulG(U1,J,eone)],eeq(YQ,rhs),divLinear)
