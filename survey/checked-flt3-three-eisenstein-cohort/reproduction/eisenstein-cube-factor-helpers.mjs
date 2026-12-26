import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {BezE,EGcd} from './eisenstein-gcd-helpers.mjs'
import {CopE,LinE} from './eisenstein-coprime-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import './eisenstein-gcd-applications.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
const A=ecode(),B=ecode(),C=ecode(),G=ecode(),X=ecode(),Y=ecode(),U=ecode(),V=ecode(),S=ecode(),T=ecode()
const eref=X=>use('ei_eeq_refl',...flat(X)),em=emul
export const eSq=X=>em(X,X)
export const eCube=X=>em(eSq(X),X)
const eoneR=X=>use('ei_emul_one',...flat(X))
const eoneL=X=>eTrans(em(eone,X),em(X,eone),X,eComm(eone,X),eoneR(X))
const nzLeft=neg(eeq(G,ezero)),GX=em(G,X),GY=em(G,Y)
const eqA=eeq(GX,A),eqC=eeq(GY,C),AB=em(A,B),C3=eCube(C),G2=eSq(G),G3=eCube(G),Y2=eSq(Y),Y3=eCube(Y)
const L=LinE(A,C,U,V),Ln=LinE(X,Y,U,V),gLn=em(G,Ln)
lemma('ei_ediv_nonzero_divisor',flat(G,A),[DivE(G,A),eNonzero(A)],eNonzero(G),intro(obtainAll(flat(X),eeq(GX,A),'hyp',
 mp(eeq(A,ezero),'hyp',eTrans(A,GX,ezero,eSym(GX,A),eTrans(GX,em(ezero,X),ezero,eMulCong(G,ezero,X,X,'hyp',eref(X)),eTrans(em(ezero,X),em(X,ezero),ezero,eComm(ezero,X),use('ei_emul_zero',...flat(X)))))))))
const coeffTerm=(U,X,A)=>eTrans(em(U,A),em(U,em(G,X)),em(G,em(U,X)),eMulCong(U,U,A,em(G,X),eref(U),eSym(em(G,X),A)),eTrans(em(U,em(G,X)),em(em(U,G),X),em(G,em(U,X)),eSym(em(em(U,G),X),em(U,em(G,X)),eAssoc(U,G,X)),eTrans(em(em(U,G),X),em(em(G,U),X),em(G,em(U,X)),eMulCong(em(U,G),em(G,U),X,X,eComm(U,G),eref(X)),eAssoc(G,U,X))))
const coeffEq=eTrans(L,eadd(em(G,em(U,X)),em(G,em(V,Y))),gLn,eAddCong(em(U,A),em(G,em(U,X)),em(V,C),em(G,em(V,Y)),coeffTerm(U,X,A),coeffTerm(V,Y,C)),eSym(gLn,eadd(em(G,em(U,X)),em(G,em(V,Y))),use('ei_eleft_distrib',...flat(G,em(U,X),em(V,Y)))))
const cancelG=eTrans(gLn,L,em(G,eone),eSym(L,gLn,coeffEq),eTrans(L,G,em(G,eone),'hyp',eSym(em(G,eone),G,eoneR(G))))
lemma('ei_gcd_coprime_quotients',flat(A,C,G,X,Y),[eNonzero(G),eqA,eqC,BezE(A,C,G)],CopE(X,Y),obtainAll(flat(U,V),eeq(L,G),'hyp',witnesses(flat(U,V),apply('ei_domain_cancel',flat(G,Ln,eone),['hyp',cancelG]))))
lemma('ei_cube_congr',flat(A,B),[eeq(A,B)],eeq(eCube(A),eCube(B)),eMulCong(eSq(A),eSq(B),A,B,eMulCong(A,B,A,B),'hyp'))
const p0=eCube(GY),p1=em(em(G2,Y2),GY),p2=em(G3,Y3),p3=em(G,em(G2,Y3))
const cubeProd=eTrans(p0,p1,p2,eMulCong(eSq(GY),em(G2,Y2),GY,GY,use('ei_emul_interchange',...flat(G,Y,G,Y)),eref(GY)),use('ei_emul_interchange',...flat(G2,Y2,G,Y)))
const cubeReorg=eTrans(p2,em(em(G,G2),Y3),p3,eMulCong(G3,em(G,G2),Y3,Y3,eComm(G2,G),eref(Y3)),eAssoc(G,G2,Y3))
lemma('ei_cube_product_expand',flat(G,Y),[],eeq(p0,p3),eTrans(p0,p2,p3,cubeProd,cubeReorg))
const lhs=em(G,em(X,B)),rhs=em(G,em(G2,Y3))
const cEq=eTrans(lhs,em(GX,B),rhs,eSym(em(GX,B),lhs,eAssoc(G,X,B)),eTrans(em(GX,B),AB,rhs,eMulCong(GX,A,B,B,'hyp',eref(B)),eTrans(AB,C3,rhs,'hyp',eTrans(C3,eCube(GY),rhs,apply('ei_cube_congr',flat(C,GY),[eSym(GY,C)]),use('ei_cube_product_expand',...flat(G,Y))))))
lemma('ei_cube_cancel_common',flat(A,B,C,G,X,Y),[eNonzero(G),eqA,eqC,eeq(AB,C3)],eeq(em(X,B),em(G2,Y3)),apply('ei_domain_cancel',flat(G,em(X,B),em(G2,Y3)),['hyp',cEq]))
export const AssocUnit=(A,B)=>{const U=ecode();return exists(flat(U),and(UnitE(U),eeq(em(A,U),B)))}
const AU=em(A,U),BV=em(B,V),AUV=em(A,em(U,V))
const assocCancel=eTrans(AUV,em(AU,V),em(A,eone),eSym(em(AU,V),AUV,eAssoc(A,U,V)),eTrans(em(AU,V),BV,em(A,eone),eMulCong(AU,B,V,V,'hyp',eref(V)),eTrans(BV,A,em(A,eone),'hyp',eSym(em(A,eone),A,eoneR(A)))))
lemma('ei_mutual_div_unit',flat(A,B),[eNonzero(A),DivE(A,B),DivE(B,A)],AssocUnit(A,B),obtainAll(flat(U),eeq(AU,B),'hyp',obtainAll(flat(V),eeq(BV,A),'hyp',
 witnesses(flat(U),both(witnesses(flat(V),apply('ei_domain_cancel',flat(A,em(U,V),eone),['hyp',assocCancel])),'hyp')))))
const reduced=eeq(em(X,B),em(G2,Y3)),nzG2=eNonzero(G2)
const coprimeProduct=(A,B,C,h='hyp',k='hyp')=>apply('ei_coprime_mul_gcd',flat(A,B,C),[h,k])
const copXY3=coprimeProduct(X,Y2,Y,coprimeProduct(X,Y,Y),'hyp')
const copG2B=apply('ei_coprime_sym',flat(B,G2),[coprimeProduct(B,G,G,apply('ei_coprime_sym',flat(G,B)),apply('ei_coprime_sym',flat(G,B)))])
const DT=ecode(),ZT=ecode(),XBT=em(X,B),DZT=em(DT,ZT),red=eeq(XBT,DZT)
const divXDT=apply('ei_coprime_cancel',flat(X,ZT,DT),['hyp',apply('ei_ediv_right_congr',flat(X,DZT,em(ZT,DT)),[witnesses(flat(B),'hyp'),eComm(DT,ZT)])])
const divDTX=apply('ei_coprime_cancel',flat(DT,B,X),['hyp',apply('ei_ediv_right_congr',flat(DT,XBT,em(B,X)),[witnesses(flat(ZT),eSym(XBT,DZT)),eComm(X,B)])])
lemma('ei_cube_reduced_assoc',flat(X,B,DT,ZT),[eNonzero(DT),CopE(X,ZT),CopE(DT,B),red],AssocUnit(DT,X),have(DivE(X,DT),divXDT,have(DivE(DT,X),divDTX,apply('ei_mutual_div_unit',flat(DT,X)))))
lemma('ei_cube_reduced_divisibility',flat(X,B,G,Y),[eNonzero(G),CopE(X,Y),CopE(G,B),reduced],AssocUnit(G2,X),have(CopE(X,Y3),copXY3,have(CopE(G2,B),copG2B,have(nzG2,apply('ei_domain_no_zero_product',flat(G,G)),apply('ei_cube_reduced_assoc',flat(X,B,G2,Y3))))))
export const CubeUnit=A=>{const G0=ecode(),U0=ecode();return exists(flat(G0,U0),and(UnitE(U0),eeq(em(eCube(G0),U0),A)))}
const target=CubeUnit(A)
const xu=eeq(em(G2,U),X),cubeResult=eTrans(em(G3,U),em(G,em(G2,U)),A,
 eTrans(em(G3,U),em(em(G,G2),U),em(G,em(G2,U)),eMulCong(G3,em(G,G2),U,U,eComm(G2,G),eref(U)),eAssoc(G,G2,U)),
 eTrans(em(G,em(G2,U)),GX,A,eMulCong(G,G,em(G2,U),X,eref(G),'hyp'),'hyp'))
lemma('ei_cube_factor_finish',flat(A,G,X),[eqA,AssocUnit(G2,X)],CubeUnit(A),obtainAll(flat(U),and(UnitE(U),xu),'hyp',unpack([UnitE(U),xu],'hyp',witnesses(flat(G,U),both('hyp',cubeResult)))))
const reduce=have(CopE(X,Y),apply('ei_gcd_coprime_quotients',flat(A,C,G,X,Y)),have(reduced,apply('ei_cube_cancel_common',flat(A,B,C,G,X,Y)),have(CopE(G,B),apply('ei_coprime_div_left',flat(G,A,B)),have(AssocUnit(G2,X),apply('ei_cube_reduced_divisibility',flat(X,B,G,Y)),apply('ei_cube_factor_finish',flat(A,G,X))))))
lemma('ei_coprime_cube_factor',flat(A,B,C),[eNonzero(A),CopE(A,B),eeq(AB,C3)],target,
 obtainAll(flat(G),EGcd(A,C,G),apply('ei_gcd_any',flat(A,C)),unpack([enorm(G),DivE(G,A),DivE(G,C),BezE(A,C,G)],'hyp',have(eNonzero(G),apply('ei_ediv_nonzero_divisor',flat(G,A)),obtainAll(flat(X),eqA,'hyp',obtainAll(flat(Y),eqC,'hyp',reduce))))))
