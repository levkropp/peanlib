import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import './eisenstein-lambda-prime-helpers.mjs'
import {L2,L3,L4,L6,W2} from './eisenstein-lambda-powers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {either} from '../tools/sequence.mjs'
const A=ecode(),Z=ecode(),S=ecode(),U=ecode(),V=ecode(),T=ecode(),F=ecode()
const em=emul,eref=X=>use('ei_eeq_refl',...flat(X)),dA=DivE(lambda,A),dS=DivE(lambda,S)
const dGraph=(X,Y,R,h='hyp',k='hyp')=>apply('ei_ediv_right_congr',flat(X,Y,R),[h,k])
const sqPred=have(either(dA,dA),apply('ei_lambda_prime',flat(A,A),[dGraph(lambda,S,em(A,A),'hyp',eSym(em(A,A),S))]),['dne',intro(mp(dA,'hyp',mp(neg(dA),'hyp','hyp')))])
lemma('ei_lambda_dvd_cube_graph',flat(A,Z),[DivE(lambda,Z),CubeG(A,Z)],dA,obtainAll(flat(S),Cubes(A,S,Z),'hyp',unpack([MulG(A,A,S),MulG(S,A,Z)],'hyp',
 have(either(dS,dA),apply('ei_lambda_prime',flat(S,A),[dGraph(lambda,Z,em(S,A),'hyp',eSym(em(S,A),Z))]),cases(dA,dS,sqPred,mp(neg(dS),'hyp','hyp'))))))
lemma('ei_lambda_cube_graph_const',[],[],CubeG(lambda,L3),witnesses(flat(L2),both(use('ei_lambda_square'),both('ring','ring'))))
lemma('ei_lambda2_cube_graph_const',[],[],CubeG(L2,L6),witnesses(flat(L4),both(use('ei_lambda_sq_sq_const'),both('ring','ring'))))
const CU=em(lambda,U),L3F=em(L3,F),L4V=em(L4,V),LMV=em(L3,em(lambda,V))
const eqP=apply('ei_cube_graph_mul_read',flat(lambda,U,A,L3,F,Z),['hyp',use('ei_lambda_cube_graph_const'),'hyp','hyp'])
const f4eq=eTrans(L4V,em(em(L3,lambda),V),LMV,eMulCong(L4,em(L3,lambda),V,V,eSym(em(L3,lambda),L4,use('ei_lambda_cube_lambda_const')),eref(V)),eAssoc(L3,lambda,V))
const prodE=eTrans(L3F,Z,LMV,eqP,eTrans(Z,L4V,LMV,eSym(L4V,Z),f4eq))
const cancel=apply('ei_domain_cancel',flat(L3,em(lambda,V),F),[use('ei_lambda3_nonzero'),eSym(L3F,LMV,prodE)])
const end=obtainAll(flat(T),MulG(lambda,T,U),'hyp',witnesses(flat(T),
 eTrans(em(L2,T),em(em(lambda,lambda),T),A,eMulCong(L2,em(lambda,lambda),T,T,eSym(em(lambda,lambda),L2,use('ei_lambda_square')),eref(T)),
 eTrans(em(em(lambda,lambda),T),em(lambda,em(lambda,T)),A,eAssoc(lambda,lambda,T),eTrans(em(lambda,em(lambda,T)),CU,A,eMulCong(lambda,lambda,em(lambda,T),U,eref(lambda),'hyp'),'hyp')))))
lemma('ei_lambda4_cube_graph_to_lambda2',flat(A,Z),[DivE(lambda,A),CubeG(A,Z),DivE(L4,Z)],DivE(L2,A),obtainAll(flat(U),MulG(lambda,U,A),'hyp',
 obtainAll(flat(V),MulG(L4,V,Z),'hyp',obtainAll(flat(F),and(enorm(F),CubeG(U,F)),apply('ei_cube_graph_total',flat(U)),unpack([enorm(F),CubeG(U,F)],'hyp',
 have(DivE(lambda,F),witnesses(flat(V),cancel),have(DivE(lambda,U),apply('ei_lambda_dvd_cube_graph',flat(U,F)),end)))))))
