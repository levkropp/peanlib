import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {BezE,EGcd} from './eisenstein-gcd-helpers.mjs'
import {CopE,LinE} from './eisenstein-coprime-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import './eisenstein-gcd-applications.mjs'
import {AssocUnit} from './eisenstein-cube-factor-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
const A=ecode(),B=ecode(),C=ecode(),D=ecode(),E=ecode(),F=ecode(),G=ecode(),X=ecode(),Y=ecode(),Z=ecode(),S=ecode(),T=ecode(),U=ecode(),V=ecode(),W=ecode(),P=ecode()
const eref=X=>use('ei_eeq_refl',...flat(X)),em=emul
export const MulG=(A,B,C)=>eeq(em(A,B),C)
export const CubeG=(A,C)=>{const S=ecode();return exists(flat(S),and(MulG(A,A,S),MulG(S,A,C)))}
export const Cubes=(A,S,C)=>and(MulG(A,A,S),MulG(S,A,C))
const gCubes=(A,S,C,body,p='hyp')=>obtainAll(flat(S),Cubes(A,S,C),p,unpack([MulG(A,A,S),MulG(S,A,C)],'hyp',body))
lemma('ei_cube_graph_total',flat(A),[],exists(flat(Z),and(enorm(Z),CubeG(A,Z))),normalizeE(em(A,A),S,unpack([enorm(S),MulG(A,A,S)],'hyp',
 normalizeE(em(S,A),Z,unpack([enorm(Z),MulG(S,A,Z)],'hyp',witnesses(flat(Z),both('hyp',witnesses(flat(S),both('hyp','hyp')))))))))
const ST=eTrans(S,em(A,A),T,eSym(em(A,A),S),'hyp')
lemma('ei_cube_graph_unique',flat(A,X,Y),[CubeG(A,X),CubeG(A,Y)],eeq(X,Y),gCubes(A,S,X,gCubes(A,T,Y,eTrans(X,em(S,A),Y,eSym(em(S,A),X),eTrans(em(S,A),em(T,A),Y,eMulCong(S,T,A,A,ST,eref(A)),'hyp')))))
const sB=eTrans(em(B,B),em(A,A),S,eMulCong(B,A,B,A,eSym(A,B),eSym(A,B)),'hyp')
const zB=eTrans(em(S,B),em(S,A),X,eMulCong(S,S,B,A,eref(S),eSym(A,B)),'hyp')
lemma('ei_cube_graph_congr',flat(A,B,X),[CubeG(A,X),eeq(A,B)],CubeG(B,X),gCubes(A,S,X,witnesses(flat(S),both(sB,zB))))
const AB=em(A,B),SS=em(S,T),XY=em(X,Y)
const eSqC=eTrans(em(C,C),em(AB,AB),P,eMulCong(C,AB,C,AB,eSym(AB,C),eSym(AB,C)),
 eTrans(em(AB,AB),em(em(A,A),em(B,B)),P,use('ei_emul_interchange',...flat(A,B,A,B)),
 eTrans(em(em(A,A),em(B,B)),SS,P,eMulCong(em(A,A),S,em(B,B),T),'hyp')))
const eCubeC=eTrans(em(P,C),em(SS,AB),Z,eMulCong(P,SS,C,AB,eSym(SS,P),eSym(AB,C)),
 eTrans(em(SS,AB),em(em(S,A),em(T,B)),Z,use('ei_emul_interchange',...flat(S,T,A,B)),
 eTrans(em(em(S,A),em(T,B)),XY,Z,eMulCong(em(S,A),X,em(T,B),Y),'hyp')))
lemma('ei_cube_graph_mul',flat(A,B,C,X,Y,Z),[MulG(A,B,C),CubeG(A,X),CubeG(B,Y),MulG(X,Y,Z)],CubeG(C,Z),gCubes(A,S,X,gCubes(B,T,Y,normalizeE(SS,P,unpack([enorm(P),MulG(S,T,P)],'hyp',witnesses(flat(P),both(eSqC,eCubeC)))))))
lemma('ei_cube_graph_mul_read',flat(A,B,C,X,Y,Z),[MulG(A,B,C),CubeG(A,X),CubeG(B,Y),CubeG(C,Z)],MulG(X,Y,Z),apply('ei_cube_graph_unique',flat(C,XY,Z),[apply('ei_cube_graph_mul',flat(A,B,C,X,Y,XY),['hyp','hyp','hyp',eref(XY)]),'hyp']))
// Compact quotient cube cancellation avoids any nested raw cube term.
const GX=em(G,X),GY=em(G,Y),AXB=em(A,B),D2F=em(D,F),GDF=em(G,D2F),XB=em(X,B)
const eCubeProd=apply('ei_cube_graph_mul_read',flat(G,Y,C,E,F,Z),['hyp',witnesses(flat(D),both('hyp','hyp')),'hyp','hyp'])
const eEG= eTrans(E,em(D,G),em(G,D),eSym(em(D,G),E),eComm(D,G))
const proofReduced=eTrans(em(G,XB),em(GX,B),GDF,eSym(em(GX,B),em(G,XB),eAssoc(G,X,B)),
 eTrans(em(GX,B),AXB,GDF,eMulCong(GX,A,B,B,'hyp',eref(B)),
 eTrans(AXB,Z,GDF,'hyp',eTrans(Z,em(E,F),GDF,eSym(em(E,F),Z,eCubeProd),
 eTrans(em(E,F),em(em(G,D),F),GDF,eMulCong(E,em(G,D),F,F,eEG,eref(F)),eAssoc(G,D,F))))))
lemma('ei_cube_graph_cancel_common',flat(A,B,C,G,X,Y,D,E,F,Z),[eNonzero(G),MulG(G,X,A),MulG(G,Y,C),MulG(G,G,D),MulG(D,G,E),CubeG(Y,F),CubeG(C,Z),MulG(A,B,Z)],
 MulG(D,F,XB), // equality direction adjusted below
 eSym(XB,D2F,apply('ei_domain_cancel',flat(G,XB,D2F),['hyp',proofReduced])))
export const CubeUnitG=A=>{const B=ecode(),C=ecode(),U=ecode();return exists(flat(B,C,U),conj(CubeG(B,C),UnitE(U),MulG(C,U,A)))}
const cprod=(A,B,C,h='hyp',k='hyp')=>apply('ei_coprime_mul_gcd',flat(A,B,C),[h,k])
const copConR=(A,B,C,h='hyp',k='hyp')=>apply('ei_bez_congr',flat(A,B,A,C,eone),[h,eref(A),k])
const copConL=(A,B,C,h='hyp',k='hyp')=>apply('ei_bez_congr',flat(A,B,C,B,eone),[h,k,eref(B)])
const copYS=copConR(X,em(Y,Y),S,cprod(X,Y,Y),'hyp')
const copYF=copConR(X,em(S,Y),F,cprod(X,S,Y),'hyp')
lemma('ei_coprime_cube_graph',flat(X,Y,F),[CopE(X,Y),CubeG(Y,F)],CopE(X,F),gCubes(Y,S,F,have(CopE(X,S),copYS,copYF)))
const copGD=apply('ei_coprime_sym',flat(B,D),[copConR(B,em(G,G),D,cprod(B,G,G,apply('ei_coprime_sym',flat(G,B)),apply('ei_coprime_sym',flat(G,B))),'hyp')])
lemma('ei_coprime_square_graph',flat(G,B,D),[CopE(G,B),MulG(G,G,D)],CopE(D,B),copGD)
const endProof=eTrans(em(E,U),em(em(G,D),U),A,
 eMulCong(E,em(G,D),U,U,eTrans(E,em(D,G),em(G,D),eSym(em(D,G),E),eComm(D,G)),eref(U)),
 eTrans(em(em(G,D),U),em(G,em(D,U)),A,eAssoc(G,D,U),eTrans(em(G,em(D,U)),GX,A,eMulCong(G,G,em(D,U),X,eref(G),'hyp'),'hyp')))
lemma('ei_cube_graph_finish',flat(A,G,X,D,E),[MulG(G,X,A),MulG(G,G,D),MulG(D,G,E),AssocUnit(D,X)],CubeUnitG(A),
 obtainAll(flat(U),and(UnitE(U),MulG(D,U,X)),'hyp',unpack([UnitE(U),MulG(D,U,X)],'hyp',witnesses(flat(G,E,U),pack(witnesses(flat(D),both('hyp','hyp')),'hyp',endProof)))))
const finalCore=have(CopE(X,Y),apply('ei_gcd_coprime_quotients',flat(A,C,G,X,Y)),
 have(CopE(G,B),apply('ei_coprime_div_left',flat(G,A,B)),
 have(CopE(X,F),apply('ei_coprime_cube_graph',flat(X,Y,F)),
 have(CopE(D,B),apply('ei_coprime_square_graph',flat(G,B,D)),
 have(eNonzero(D),apply('ei_enz_congr',flat(em(G,G),D),[apply('ei_domain_no_zero_product',flat(G,G)),'hyp']),
 have(eeq(XB,D2F),eSym(D2F,XB,apply('ei_cube_graph_cancel_common',flat(A,B,C,G,X,Y,D,E,F,Z))),
 have(AssocUnit(D,X),apply('ei_cube_reduced_assoc',flat(X,B,D,F)),
 apply('ei_cube_graph_finish',flat(A,G,X,D,E)))))))))
lemma('ei_coprime_cube_graph_factor',flat(A,B,C,Z),[eNonzero(A),CopE(A,B),CubeG(C,Z),MulG(A,B,Z)],CubeUnitG(A),
 obtainAll(flat(G),EGcd(A,C,G),apply('ei_gcd_any',flat(A,C)),unpack([enorm(G),DivE(G,A),DivE(G,C),BezE(A,C,G)],'hyp',
 have(eNonzero(G),apply('ei_ediv_nonzero_divisor',flat(G,A)),
 obtainAll(flat(X),MulG(G,X,A),'hyp',obtainAll(flat(Y),MulG(G,Y,C),'hyp',
 normalizeE(em(G,G),D,unpack([enorm(D),MulG(G,G,D)],'hyp',
 normalizeE(em(D,G),E,unpack([enorm(E),MulG(D,G,E)],'hyp',
 obtainAll(flat(F),and(enorm(F),CubeG(Y,F)),apply('ei_cube_graph_total',flat(Y)),unpack([enorm(F),CubeG(Y,F)],'hyp',finalCore))))))))))))
