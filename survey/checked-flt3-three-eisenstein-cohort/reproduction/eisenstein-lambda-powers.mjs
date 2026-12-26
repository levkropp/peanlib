import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {IRes,DivE,lRes,rCong,rAdd,rMul,rNat,rScaleZero,rNegZero,rChange,l2Res} from './eisenstein-lambda-helpers.mjs'
import './eisenstein-lambda-prime-helpers.mjs'
import {IMod,EMod,eModTrans,eModMul,eModAdd,eCube,iModRes,resIMod} from './eisenstein-mod-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import './eisenstein-coprime-helpers.mjs'
import './eisenstein-cube-factor-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {change,ne} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {modEq as M} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
import {iff} from '../tools/divisibility.mjs'
const A=ecode(),B=ecode(),C=ecode(),D=ecode(),S=ecode(),T=ecode(),U=ecode(),V=ecode(),[a,b]=A
const em=emul,eref=X=>use('ei_eeq_refl',...flat(X)),negE=(X,Y,h='hyp')=>intro(mp(eeq(X,ezero),'hyp',eTrans(X,Y,ezero,h,'hyp')))
export const L2=[i0,ineg(iN(3))],L3=[iN(3),iN(6)],L4=[ineg(iN(9)),ineg(iN(9))],L6=[ineg(iN(27)),i0],W2=[ineg(i1),ineg(i1)]
const N9=escalar(iN(9)),L4f=em(N9,W2)
lemma('ei_lambda_cube_const',[],[],eeq(eCube(lambda),L3),both('ring','ring'))
lemma('ei_lambda_sq_sq_const',[],[],eeq(em(L2,L2),L4),both('ring','ring'))
lemma('ei_lambda_cube_lambda_const',[],[],eeq(em(L3,lambda),L4),both('ring','ring'))
lemma('ei_lambda_sq_cube_const',[],[],eeq(eCube(L2),L6),both('ring','ring'))
lemma('ei_lambda_four_two_const',[],[],eeq(em(L4,L2),L6),both('ring','ring'))
lemma('ei_lambda4_is_scalar9_unit',[],[],eeq(L4,L4f),both('ring','ring'))
lemma('ei_omega_square',[],[],eeq(em(omega,omega),W2),both('ring','ring'))
lemma('ei_omega_cube',[],[],eeq(eCube(omega),eone),both('ring','ring'))
lemma('ei_omega_inv',[],[],eeq(em(omega,W2),eone),both('ring','ring'))
lemma('ei_omega_unit',[],[],UnitE(omega),witnesses(flat(W2),use('ei_omega_inv')))
lemma('ei_omega2_unit',[],[],UnitE(W2),witnesses(flat(omega),eTrans(em(W2,omega),em(omega,W2),eone,eComm(W2,omega),use('ei_omega_inv'))))
lemma('ei_lambda_nonzero',[],[],eNonzero(lambda),intro(mp(eq(0,1),ne(0,1,witness(0)),via(ieq(lambda[0],i0)[1],'ring',ieq(lambda[0],i0)[2],left(ieq(lambda[1],i0)),'ring'))))
const constNonzero=(A,j)=>intro(mp(eq(0,j),ne(0,j,witness(j-1)),via(ieq(A[0],i0)[1],'ring',ieq(A[0],i0)[2],left(ieq(A[1],i0)),'ring')))
lemma('ei_lambda3_nonzero',[],[],eNonzero(L3),intro(mp(eq(0,3),ne(0,3,witness(2)),sym(via(ieq(L3[0],i0)[1],'ring',ieq(L3[0],i0)[2],left(ieq(L3[1],i0)),'ring')))))
lemma('ei_ediv_left_congr',flat(A,B,C),[DivE(A,C),eeq(A,B)],DivE(B,C),obtainAll(flat(S),eeq(em(A,S),C),'hyp',witnesses(flat(S),eTrans(em(B,S),em(A,S),C,eMulCong(B,A,S,S,eSym(A,B),eref(S)),'hyp'))))
const eqDiv=(A,B,C,h='hyp',k='hyp')=>apply('ei_ediv_left_congr',flat(A,B,C),[h,k])
const eqRightDiv=(A,B,C,h='hyp',k='hyp')=>apply('ei_ediv_right_congr',flat(A,B,C),[h,k])
const mulDiv=(A,B,C,h='hyp')=>apply('ei_ediv_mul_right',flat(A,B,C),[h])
const dtrans=(A,B,C,h='hyp',k='hyp')=>apply('ei_ediv_trans',flat(A,B,C),[h,k])
lemma('ei_ediv_factor_mul',flat(A,B,C,D),[DivE(A,C),DivE(B,D)],DivE(em(A,B),em(C,D)),obtainAll(flat(S),eeq(em(A,S),C),'hyp',obtainAll(flat(T),eeq(em(B,T),D),'hyp',
 witnesses(flat(em(S,T)),eTrans(em(em(A,B),em(S,T)),em(em(A,S),em(B,T)),em(C,D),use('ei_emul_interchange',...flat(A,B,S,T)),eMulCong(em(A,S),C,em(B,T),D))))))
const paDiv=DivE(lambda,A),paSq=DivE(lambda,em(A,A))
lemma('ei_lambda_dvd_cube',flat(A),[DivE(lambda,eCube(A))],paDiv,
 have(either(paSq,paDiv),apply('ei_lambda_prime',flat(em(A,A),A)),
 cases(paDiv,paSq,have(either(paDiv,paDiv),apply('ei_lambda_prime',flat(A,A)),
 ['dne',intro(mp(paDiv,'hyp',mp(neg(paDiv),'hyp','hyp')))]),mp(neg(paSq),'hyp','hyp'))))
// If L4 divides C^3 and lambda divides C, obtain lambda^2 divides C by canceling L3.
const CU=em(lambda,U),UC3=eCube(U),FC=em(L3,UC3),F4=em(L4,V)

const cubeProduct=(X,Y)=>eTrans(eCube(em(X,Y)),em(X,em(em(X,X),eCube(Y))),em(eCube(X),eCube(Y)),
 use('ei_cube_product_expand',...flat(X,Y)),eSym(em(eCube(X),eCube(Y)),em(X,em(em(X,X),eCube(Y))),
 eTrans(em(eCube(X),eCube(Y)),em(em(X,em(X,X)),eCube(Y)),em(X,em(em(X,X),eCube(Y))),eMulCong(eCube(X),em(X,em(X,X)),eCube(Y),eCube(Y),eComm(em(X,X),X),eref(eCube(Y))),eAssoc(X,em(X,X),eCube(Y)))))
const cCube=eTrans(eCube(C),eCube(CU),FC,apply('ei_cube_congr',flat(C,CU),[eSym(CU,C)]),
 eTrans(eCube(CU),em(eCube(lambda),UC3),FC,cubeProduct(lambda,U),eMulCong(eCube(lambda),L3,UC3,UC3,use('ei_lambda_cube_const'),eref(UC3))))
const f4eq=eTrans(F4,em(em(L3,lambda),V),em(L3,em(lambda,V)),eMulCong(L4,em(L3,lambda),V,V,eSym(em(L3,lambda),L4,use('ei_lambda_cube_lambda_const')),eref(V)),eAssoc(L3,lambda,V))
const divCube=eTrans(FC,eCube(C),em(L3,em(lambda,V)),eSym(eCube(C),FC,cCube),eTrans(eCube(C),F4,em(L3,em(lambda,V)),eSym(F4,eCube(C)),f4eq))
const quotientCube=apply('ei_domain_cancel',flat(L3,em(lambda,V),UC3),[use('ei_lambda3_nonzero'),eSym(FC,em(L3,em(lambda,V)),divCube)])
const end2=obtainAll(flat(T),eeq(em(lambda,T),U),'hyp',witnesses(flat(T),eTrans(em(L2,T),em(em(lambda,lambda),T),C,
 eMulCong(L2,em(lambda,lambda),T,T,eSym(em(lambda,lambda),L2,use('ei_lambda_square')),eref(T)),eTrans(em(em(lambda,lambda),T),em(lambda,em(lambda,T)),C,eAssoc(lambda,lambda,T),eTrans(em(lambda,em(lambda,T)),CU,C,eMulCong(lambda,lambda,em(lambda,T),U,eref(lambda),'hyp'),'hyp')))))
lemma('ei_lambda4_cube_to_lambda2',flat(C),[DivE(lambda,C),DivE(L4,eCube(C))],DivE(L2,C),obtainAll(flat(U),eeq(CU,C),'hyp',obtainAll(flat(V),eeq(F4,eCube(C)),'hyp',have(DivE(lambda,UC3),witnesses(flat(V),quotientCube),have(DivE(lambda,U),apply('ei_lambda_dvd_cube',flat(U)),end2)))))
