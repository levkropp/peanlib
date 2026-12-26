import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE,lRes} from './eisenstein-lambda-helpers.mjs'
import {L2,W2} from './eisenstein-lambda-powers.mjs'
import './eisenstein-rotate-helpers.mjs'
import {CopE} from './eisenstein-coprime-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import './eisenstein-cubeunit-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {either} from '../tools/sequence.mjs'
const A=ecode(),B=ecode(),B1=ecode(),Q=ecode(),R=ecode(),U=ecode(),W=ecode(),em=emul
const oneL=X=>eTrans(em(eone,X),em(X,eone),X,eComm(eone,X),use('ei_emul_one',...flat(X)))
const eref=X=>use('ei_eeq_refl',...flat(X))
lemma('ei_omega_cube_graph',[],[],CubeG(omega,eone),witnesses(flat(W2),both(use('ei_omega_square'),eTrans(em(W2,omega),em(omega,W2),eone,eComm(W2,omega),use('ei_omega_inv')))))
lemma('ei_omega2_cube_graph',[],[],CubeG(W2,eone),witnesses(flat(omega),both(both('ring','ring'),use('ei_omega_inv'))))
lemma('ei_unit_left_lambda_free',flat(U,B),[UnitE(U),neg(DivE(lambda,B))],neg(DivE(lambda,em(U,B))),intro(obtainAll(flat(W),MulG(U,W,eone),'hyp',
 mp(DivE(lambda,B),'hyp',apply('ei_ediv_right_congr',flat(lambda,em(em(U,B),W),B),[apply('ei_ediv_mul_right',flat(lambda,em(U,B),W)),
 eTrans(em(em(U,B),W),em(em(U,W),B),B,use('ei_emul_rotate',...flat(U,B,W)),eTrans(em(em(U,W),B),em(eone,B),B,eMulCong(em(U,W),eone,B,B,'hyp',eref(B)),oneL(B)))])))))
const goal=exists(flat(B1),conj(CubeG(B1,Q),CopE(A,B1),neg(DivE(lambda,B1)),DivE(L2,eadd(A,B1))))
const bs=[B,em(omega,B),em(W2,B)],rotateForms=bs.map(Bi=>DivE(L2,eadd(A,Bi)))
const case0=witnesses(flat(B),pack('hyp','hyp','hyp','hyp'))
const rotCase=j=>{
 const K=j===1?omega:W2,unit=j===1?'ei_omega_unit':'ei_omega2_unit',cube=j===1?'ei_omega_cube_graph':'ei_omega2_cube_graph',Bi=bs[j]
 return witnesses(flat(Bi),pack(
 apply('ei_cube_graph_mul',flat(K,B,Bi,eone,Q,Q),[eref(Bi),use(cube),'hyp',oneL(Q)]),
 apply('ei_coprime_mul_gcd',flat(A,K,B),[apply('ei_coprime_unit',flat(A,K),[use(unit)]),'hyp']),
 apply('ei_unit_left_lambda_free',flat(K,B),[use(unit),'hyp']),'hyp'))
}
lemma('ei_rotate_preserves_solution',flat(A,B,Q),[lRes(eadd(A,B),0),neg(DivE(lambda,B)),CopE(A,B),CubeG(B,Q)],goal,
 have(either(rotateForms[0],either(rotateForms[1],rotateForms[2])),apply('ei_lambda_rotate_square',flat(A,B)),
 cases(goal,rotateForms[0],case0,have(either(rotateForms[1],rotateForms[2]),mp(neg(rotateForms[0]),'hyp','hyp'),cases(goal,rotateForms[1],rotCase(1),have(rotateForms[2],mp(neg(rotateForms[1]),'hyp','hyp'),rotCase(2)))))))
