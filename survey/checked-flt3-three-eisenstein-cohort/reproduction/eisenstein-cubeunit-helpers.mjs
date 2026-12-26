import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import {units,UnitSet,orList,altProof,splitAlt} from './eisenstein-unit-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {BezE,EGcd} from './eisenstein-gcd-helpers.mjs'
import {CopE,LinE} from './eisenstein-coprime-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CubeG,MulG,Cubes,CubeUnitG} from './eisenstein-cubeg-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
const A=ecode(),B=ecode(),C=ecode(),G=ecode(),U=ecode(),V=ecode(),W=ecode(),T=ecode(),S=ecode(),P=ecode(),Q=ecode(),Z=ecode(),[n,m,k]=vars('norm n m')
const em=emul,eref=X=>use('ei_eeq_refl',...flat(X)),oneR=X=>use('ei_emul_one',...flat(X))
const oneL=X=>eTrans(em(eone,X),em(X,eone),X,eComm(eone,X),oneR(X))
lemma('ei_unit_inverse',flat(U,V),[MulG(U,V,eone)],UnitE(V),witnesses(flat(U),eTrans(em(V,U),em(U,V),eone,eComm(V,U),'hyp')))
lemma('ei_unit_mul',flat(U,V),[UnitE(U),UnitE(V)],UnitE(em(U,V)),obtainAll(flat(W),MulG(U,W,eone),'hyp',obtainAll(flat(T),MulG(V,T,eone),'hyp',
 witnesses(flat(em(W,T)),eTrans(em(em(U,V),em(W,T)),em(em(U,W),em(V,T)),eone,use('ei_emul_interchange',...flat(U,V,W,T)),eTrans(em(em(U,W),em(V,T)),em(eone,eone),eone,eMulCong(em(U,W),eone,em(V,T),eone),oneR(eone)))))))
lemma('ei_coprime_unit',flat(A,U),[UnitE(U)],CopE(A,U),obtainAll(flat(V),MulG(U,V,eone),'hyp',witnesses(flat(ezero,V),
 eTrans(LinE(A,U,ezero,V),em(V,U),eone,both('ring','ring'),eTrans(em(V,U),em(U,V),eone,eComm(V,U),'hyp')))))
const AB=em(A,B),UZ=em(U,Z),BW=em(B,W),ABW=em(A,BW)
const undo=eTrans(ABW,em(AB,W),Z,eSym(em(AB,W),ABW,eAssoc(A,B,W)),eTrans(em(AB,W),em(UZ,W),Z,eMulCong(AB,UZ,W,W,'hyp',eref(W)),
 eTrans(em(UZ,W),em(em(U,W),Z),Z,use('ei_emul_rotate',...flat(U,Z,W)),eTrans(em(em(U,W),Z),em(eone,Z),Z,eMulCong(em(U,W),eone,Z,Z,'hyp',eref(Z)),oneL(Z)))))
lemma('ei_coprime_cube_graph_unit_rhs',flat(A,B,C,U,Z),[eNonzero(A),CopE(A,B),CubeG(C,Z),UnitE(U),eeq(AB,UZ)],CubeUnitG(A),obtainAll(flat(W),MulG(U,W,eone),'hyp',
 apply('ei_coprime_cube_graph_factor',flat(A,BW,C,Z),['hyp',apply('ei_coprime_mul_gcd',flat(A,B,W),['hyp',apply('ei_coprime_unit',flat(A,W),[apply('ei_unit_inverse',flat(U,W))])]),'hyp',undo])))
// Three-factor extraction given a cube graph and a unit factor.
const BC=em(B,C),AC=em(A,C),tri=em(A,BC)
const reorderB=eTrans(em(B,AC),em(em(B,A),C),tri,eSym(em(em(B,A),C),em(B,AC),eAssoc(B,A,C)),eTrans(em(em(B,A),C),em(em(A,B),C),tri,eMulCong(em(B,A),em(A,B),C,C,eComm(B,A),eref(C)),eAssoc(A,B,C)))
const reorderC=eTrans(em(C,AB),em(AB,C),tri,eComm(C,AB),eAssoc(A,B,C))
const all3=conj(CubeUnitG(A),CubeUnitG(B),CubeUnitG(C))
lemma('ei_three_coprime_cube_graph',flat(A,B,C,G,U,Z),[eNonzero(A),eNonzero(B),eNonzero(C),CopE(A,B),CopE(A,C),CopE(B,C),CubeG(G,Z),UnitE(U),eeq(tri,UZ)],all3,pack(
 apply('ei_coprime_cube_graph_unit_rhs',flat(A,BC,G,U,Z),['hyp',apply('ei_coprime_mul_gcd',flat(A,B,C)),'hyp','hyp','hyp']),
 apply('ei_coprime_cube_graph_unit_rhs',flat(B,AC,G,U,Z),['hyp',apply('ei_coprime_mul_gcd',flat(B,A,C),[apply('ei_coprime_sym',flat(A,B)),'hyp']),'hyp','hyp',eTrans(em(B,AC),tri,UZ,reorderB,'hyp')]),
 apply('ei_coprime_cube_graph_unit_rhs',flat(C,AB,G,U,Z),['hyp',apply('ei_coprime_mul_gcd',flat(C,A,B),[apply('ei_coprime_sym',flat(A,C)),apply('ei_coprime_sym',flat(B,C))]),'hyp','hyp',eTrans(em(C,AB),tri,UZ,reorderC,'hyp')])))
// Norm is defined for every raw signed representation; proof normalizes and transports.
lemma('ei_norm_any',flat(A),[],ex(n,normG(A,n)),normalizeE(A,P,unpack([enorm(P),eeq(A,P)],'hyp',normTotal(P,n,witness(n,iTrans(enraw(A),enraw(P),iN(n),normCong(A,P),'hyp'))))))
export const normAny=(A,n,body)=>obtain(n,normG(A,n),apply('ei_norm_any',flat(A)),body)
const unitNorms=units.map(U=>normG(U,1))
lemma('ei_all_units_norm_one',flat(A),[UnitE(A)],normG(A,1),splitAlt(units.map(U=>eeq(A,U)),normG(A,1),i=>iTrans(enraw(A),enraw(units[i]),i1,normCong(A,units[i]),'ring'),apply('ei_unit_general_classification',flat(A))))
const cubeNorm=eq(m,mul(mul(n,n),n))
lemma('ei_cube_graph_norm',flat(A,Z,n,m),[normG(A,n),normG(Z,m),CubeG(A,Z)],cubeNorm,obtainAll(flat(S),Cubes(A,S,Z),'hyp',unpack([MulG(A,A,S),MulG(S,A,Z)],'hyp',
 normAny(S,k,have(eq(k,mul(n,n)),normProduct(A,A,S,n,n,k),have(eq(m,mul(k,n)),normProduct(S,A,Z,k,n,m),via(mul(k,n),'hyp',rw(k,mul(n,n),'hyp','ring'))))))))
const gCubeUnit=conj(CubeG(G,Z),UnitE(U),MulG(Z,U,A))
lemma('ei_cubeunit_norm',flat(A,G,Z,U,n,m),[gCubeUnit,normG(A,n),normG(G,m)],eq(n,mul(mul(m,m),m)),unpack([CubeG(G,Z),UnitE(U),MulG(Z,U,A)],'hyp',
 normAny(Z,k,have(normG(U,1),apply('ei_all_units_norm_one',flat(U)),have(eq(k,mul(mul(m,m),m)),apply('ei_cube_graph_norm',flat(G,Z,m,k)),via(mul(k,1),normProduct(Z,U,A,k,1,n),k,'ring','hyp'))))))
