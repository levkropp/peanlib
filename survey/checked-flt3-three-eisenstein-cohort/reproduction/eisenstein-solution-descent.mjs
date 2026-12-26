import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {L2,L3,L4,W2} from './eisenstein-lambda-powers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CopE,LinE} from './eisenstein-coprime-helpers.mjs'
import {CubeG,MulG,Cubes,CubeUnitG} from './eisenstein-cubeg-helpers.mjs'
import './eisenstein-cubeunit-helpers.mjs'
import './eisenstein-linear-descent.mjs'
import './eisenstein-unit-sign-helpers.mjs'
import './eisenstein-lambda-graph.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {either} from '../tools/sequence.mjs'
const A=ecode(),B=ecode(),C=ecode(),D=ecode(),P=ecode(),Q=ecode(),R=ecode(),U=ecode(),V=ecode(),W=ecode(),S=ecode(),X=ecode(),Y=ecode(),Z=ecode(),XP=ecode(),YP=ecode(),ZP=ecode(),UX=ecode(),UY=ecode(),UZ=ecode(),J=ecode(),Bn=ecode(),Un=ecode(),Qn=ecode(),Rn=ecode(),em=emul
export const SolCore=(A,B,C,U,P,Q,R)=>conj(eNonzero(C),neg(DivE(lambda,A)),neg(DivE(lambda,B)),DivE(lambda,C),CopE(A,B),UnitE(U),CubeG(A,P),CubeG(B,Q),CubeG(C,R),eeq(eadd(P,Q),em(U,R)))
const eref=X=>use('ei_eeq_refl',...flat(X)),oneL=X=>eTrans(em(eone,X),em(X,eone),X,eComm(eone,X),use('ei_emul_one',...flat(X)))
lemma('ei_cube_graph_base_divides',flat(A,P),[CubeG(A,P)],DivE(A,P),obtainAll(flat(S),Cubes(A,S,P),'hyp',unpack([MulG(A,A,S),MulG(S,A,P)],'hyp',
 apply('ei_ediv_right_congr',flat(A,em(S,A),P),[apply('ei_ediv_mul_right',flat(A,S,A),[witnesses(flat(A),'hyp')]),'hyp']))))
lemma('ei_cubeunit_base_divides',flat(A,P,U,B),[CubeG(A,P),MulG(P,U,B)],DivE(A,B),apply('ei_ediv_right_congr',flat(A,em(P,U),B),[apply('ei_ediv_mul_right',flat(A,P,U),[apply('ei_cube_graph_base_divides',flat(A,P))]),'hyp']))
lemma('ei_lambda_free_divisor',flat(A,B),[DivE(A,B),neg(DivE(lambda,B))],neg(DivE(lambda,A)),intro(mp(DivE(lambda,B),'hyp',apply('ei_ediv_trans',flat(lambda,A,B)))))
lemma('ei_lambda_free_neg',flat(A),[neg(DivE(lambda,A))],neg(DivE(lambda,eneg(A))),intro(obtainAll(flat(U),MulG(lambda,U,eneg(A)),'hyp',mp(DivE(lambda,A),'hyp',witnesses(flat(eneg(U)),eTrans(em(lambda,eneg(U)),eneg(em(lambda,U)),A,use('ei_emul_neg_right',...flat(lambda,U)),eTrans(eneg(em(lambda,U)),eneg(eneg(A)),A,eNegCong(em(lambda,U),eneg(A)),both('ring','ring'))))))))
lemma('ei_coprime_neg_right',flat(A,B),[CopE(A,B)],CopE(A,eneg(B)),obtainAll(flat(U,V),eeq(LinE(A,B,U,V),eone),'hyp',
 witnesses(flat(U,eneg(V)),eTrans(LinE(A,eneg(B),U,eneg(V)),LinE(A,B,U,V),eone,eAddCong(em(U,A),em(U,A),em(eneg(V),eneg(B)),em(V,B),eref(em(U,A)),both('ring','ring')),'hyp'))))
const U1=em(omega,UY),U2=em(W2,UZ),U0=eneg(UX),Rnew=em(L3,XP),eta=em(J,U2),theta=em(J,U0),eqLin=eeq(eadd(em(U1,YP),em(U2,ZP)),em(U0,Rnew)),YQ=eadd(YP,em(eta,ZP)),rhs=em(theta,Rnew)
const out=exists(flat(Bn,Un,Qn,Rn),SolCore(Y,Bn,C,Un,YP,Qn,Rn))
const lhsEq=eeq(YQ,rhs),sz=eeq(eta,eone),nsz=eeq(eta,eneg(eone))
const lhs0=eadd(YP,ZP),lhs1=eadd(YP,eneg(ZP))
const posEq=eTrans(lhs0,YQ,rhs,eAddCong(YP,YP,ZP,em(eta,ZP),eref(YP),eSym(em(eta,ZP),ZP,eTrans(em(eta,ZP),em(eone,ZP),ZP,eMulCong(eta,eone,ZP,ZP,'hyp',eref(ZP)),oneL(ZP)))),'hyp')
const negEq=eTrans(lhs1,YQ,rhs,eAddCong(YP,YP,eneg(ZP),em(eta,ZP),eref(YP),eSym(em(eta,ZP),eneg(ZP),eTrans(em(eta,ZP),em(eneg(eone),ZP),eneg(ZP),eMulCong(eta,eneg(eone),ZP,ZP,'hyp',eref(ZP)),use('ei_neg_one_mul',...flat(ZP))))),'hyp')
const endPositive=witnesses(flat(Z,theta,ZP,Rnew),pack('hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp',posEq))
const endNegative=witnesses(flat(eneg(Z),theta,eneg(ZP),Rnew),pack('hyp','hyp',apply('ei_lambda_free_neg',flat(Z)),'hyp',apply('ei_coprime_neg_right',flat(Y,Z)),'hyp','hyp',apply('ei_cube_neg_graph',flat(Z,ZP)),'hyp',negEq))
const rhsDiv=apply('ei_ediv_mul_left',flat(L2,Rnew,theta),[apply('ei_ediv_mul_right',flat(L2,L3,XP),[witnesses(flat(lambda),both('ring','ring'))])])
const sign=apply('ei_lambda_unit_sign_reduce',flat(Y,Z,YP,ZP,eta,rhs),['hyp','hyp','hyp','hyp','hyp','hyp',rhsDiv])
const newCube=apply('ei_cube_graph_mul',flat(lambda,X,C,L3,XP,Rnew),['hyp',use('ei_lambda_cube_graph_const'),'hyp',eref(Rnew)])
const outProof=have(UnitE(U1),apply('ei_unit_mul',flat(omega,UY),[use('ei_omega_unit'),'hyp']),
 have(UnitE(U2),apply('ei_unit_mul',flat(W2,UZ),[use('ei_omega2_unit'),'hyp']),have(UnitE(U0),apply('ei_neg_unit',flat(UX)),
 obtainAll(flat(J),MulG(U1,J,eone),'hyp',have(UnitE(J),apply('ei_unit_inverse',flat(U1,J)),have(UnitE(eta),apply('ei_unit_mul',flat(J,U2)),
 have(UnitE(theta),apply('ei_unit_mul',flat(J,U0)),have(CubeG(C,Rnew),newCube,have(lhsEq,apply('ei_linear_div_unit',flat(YP,ZP,XP,UX,UY,UZ,J)),
 have(either(sz,nsz),sign,cases(out,sz,endPositive,have(nsz,mp(neg(sz),'hyp','hyp'),endNegative))))))))))))
lemma('ei_signed_unit_descent_solution',flat(X,Y,Z,C,XP,YP,ZP,UX,UY,UZ),
 [eNonzero(C),DivE(lambda,C),neg(DivE(lambda,Y)),neg(DivE(lambda,Z)),CopE(Y,Z),UnitE(UX),UnitE(UY),UnitE(UZ),CubeG(X,XP),CubeG(Y,YP),CubeG(Z,ZP),MulG(lambda,X,C),eqLin],out,outProof)
