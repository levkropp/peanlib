import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE,lRes} from './eisenstein-lambda-helpers.mjs'
import {L2,L3,L4,L6,W2} from './eisenstein-lambda-powers.mjs'
import {LF} from './eisenstein-factor-pair-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CopE} from './eisenstein-coprime-helpers.mjs'
import {CubeG,MulG,Cubes,CubeUnitG} from './eisenstein-cubeg-helpers.mjs'
import {SolCore} from './eisenstein-solution-descent.mjs'
import './eisenstein-lambda-resgraph.mjs'
import './eisenstein-lambda-four-helpers.mjs'
import './eisenstein-lambda-graph.mjs'
import './eisenstein-rotate-solution.mjs'
import './eisenstein-factorization-helpers.mjs'
import './eisenstein-reduction-helpers.mjs'
import './eisenstein-cubeunit-helpers.mjs'
import './eisenstein-norm-descent.mjs'
import './eisenstein-linear-descent.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma as reg,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
const lemma=(...args)=>{try{return reg(...args)}catch(e){console.error('failed lowering',args[0]);throw e}}
const A=ecode(),B=ecode(),C=ecode(),U=ecode(),P=ecode(),Q=ecode(),R=ecode(),B1=ecode(),D=ecode(),G=ecode(),H=ecode(),X=ecode(),Y=ecode(),Z=ecode(),Q0=ecode(),XB=ecode(),YB=ecode(),ZB=ecode(),XP=ecode(),YP=ecode(),ZP=ecode(),UX=ecode(),UY=ecode(),UZ=ecode(),Cn=ecode(),Bn=ecode(),Un=ecode(),Qn=ecode(),Rn=ecode(),S=ecode(),T=ecode(),[n,k]=vars('norm n'),em=emul
const eref=X=>use('ei_eeq_refl',...flat(X)),oneL=X=>eTrans(em(eone,X),em(X,eone),X,eComm(eone,X),use('ei_emul_one',...flat(X)))
const UQ=em(U,Q0),UR=em(U,R),sumPQ=eadd(P,Q)
const solF=(A,B,C,U,P,Q,R)=>[eNonzero(C),neg(DivE(lambda,A)),neg(DivE(lambda,B)),DivE(lambda,C),CopE(A,B),UnitE(U),CubeG(A,P),CubeG(B,Q),CubeG(C,R),eeq(eadd(P,Q),em(U,R))]
const divTrans=(A,B,C,h='hyp',j='hyp')=>apply('ei_ediv_trans',flat(A,B,C),[h,j])
const divR=(D,A,B,h='hyp',j='hyp')=>apply('ei_ediv_right_congr',flat(D,A,B),[h,j])
const divMulR=(D,A,B,h='hyp')=>apply('ei_ediv_mul_right',flat(D,A,B),[h])
const divMulL=(D,A,B,h='hyp')=>apply('ei_ediv_mul_left',flat(D,A,B),[h])
const bDiv=(D,A,B)=>witnesses(flat(B),eTrans(em(D,B),em(B,D),A,eComm(D,B),'hyp'))
const unitEq=eTrans(em(UR,S),em(em(U,S),R),R,use('ei_emul_rotate',...flat(U,R,S)),eTrans(em(em(U,S),R),em(eone,R),R,eMulCong(em(U,S),eone,R,R,'hyp',eref(R)),oneL(R)))
lemma('ei_ediv_remove_left_unit',flat(D,U,R),[UnitE(U),DivE(D,UR)],DivE(D,R),obtainAll(flat(S),MulG(U,S,eone),'hyp',divR(D,em(UR,S),R,divMulR(D,UR,S),unitEq)))
const F0=LF(0,A,B1),F1=LF(1,A,B1),F2=LF(2,A,B1),pF=em(F0,em(F1,F2)),F0eq=eeq(F0,eadd(A,B1))
const setupF=[CubeG(B1,Q),CopE(A,B1),neg(DivE(lambda,B1)),DivE(L2,eadd(A,B1))]
const setupOutF=[DivE(L2,C),CubeG(B1,Q),CopE(A,B1),neg(DivE(lambda,B1)),DivE(L2,F0),eeq(pF,UR)]
const setupGoal=exists(flat(B1),conj(...setupOutF))
const rotGoal=exists(flat(B1),conj(...setupF))
const dLamR=divTrans(lambda,C,R,'hyp',apply('ei_cube_graph_base_divides',flat(C,R)))
const setupProof=have(DivE(lambda,R),dLamR,have(DivE(lambda,UR),divMulL(lambda,R,U),
 have(lRes(eadd(A,B),0),apply('ei_lambda_cube_sum_implies_residue_sum',flat(A,B,P,Q,UR)),
 have(DivE(L4,UR),apply('ei_lambda_cube_sum_four',flat(A,B,P,Q,UR)),
 have(DivE(L4,R),apply('ei_ediv_remove_left_unit',flat(L4,U,R)),
 have(DivE(L2,C),apply('ei_lambda4_cube_graph_to_lambda2',flat(C,R)),
 obtainAll(flat(B1),conj(...setupF),apply('ei_rotate_preserves_solution',flat(A,B,Q)),unpack(setupF,'hyp',
 witnesses(flat(B1),pack('hyp','hyp','hyp','hyp',divR(L2,eadd(A,B1),F0,'hyp',eSym(F0,eadd(A,B1),use('ei_factor_zero_root',...flat(A,B1)))),
 eTrans(pF,sumPQ,UR,apply('ei_factor_cube_sum_graph',flat(A,B1,P,Q)),'hyp')))))))))))
lemma('ei_descent_setup',flat(A,B,C,U,P,Q,R),[SolCore(A,B,C,U,P,Q,R)],setupGoal,unpack(solF(A,B,C,U,P,Q,R),'hyp',setupProof))
const f0eq=MulG(L4,X,F0),f1eq=MulG(lambda,Y,F1),f2eq=MulG(lambda,Z,F2),ceq=MulG(L2,D,C),prod=em(X,em(Y,Z)),redF=[f0eq,f1eq,f2eq,ceq,CubeG(D,Q0),eeq(prod,UQ),neg(DivE(lambda,Y)),neg(DivE(lambda,Z))]
const redMore=[CopE(X,Y),CopE(X,Z),CopE(Y,Z),eNonzero(X),eNonzero(Y),eNonzero(Z)]
const reducedGoal=exists(flat(X,Y,Z,D,Q0),conj(...redF,...redMore))
lemma('ei_lambda_free_nonzero',flat(T),[neg(DivE(lambda,T))],eNonzero(T),intro(mp(DivE(lambda,T),'hyp',divR(lambda,ezero,T,use('ei_ediv_zero',...flat(lambda)),eSym(T,ezero)))))
const dNonzero=apply('ei_ediv_nonzero_divisor',flat(D,C),[bDiv(D,C,L2),'hyp'])
const qNonzero=apply('ei_cube_graph_nonzero',flat(D,Q0),['hyp',dNonzero])
const uNonzero=apply('ei_unit_nonzero',flat(U))
const xnonzero=intro(mp(eeq(UQ,ezero),apply('ei_domain_no_zero_product',flat(U,Q0),[uNonzero,qNonzero]),
 eTrans(UQ,prod,ezero,eSym(prod,UQ),eTrans(prod,em(ezero,em(Y,Z)),ezero,eMulCong(X,ezero,em(Y,Z),em(Y,Z),'hyp',eref(em(Y,Z))),eTrans(em(ezero,em(Y,Z)),em(em(Y,Z),ezero),ezero,eComm(ezero,em(Y,Z)),use('ei_emul_zero',...flat(em(Y,Z))))))))
const cXY=apply('ei_reduced_factor_pair_coprime_01',flat(A,B1,X,Y),['hyp',bDiv(X,F0,L4),bDiv(Y,F1,lambda),'hyp'])
const cXZ=apply('ei_reduced_factor_pair_coprime_02',flat(A,B1,X,Z),['hyp',bDiv(X,F0,L4),bDiv(Z,F2,lambda),'hyp'])
const cYZ=apply('ei_reduced_factor_pair_coprime_12',flat(A,B1,Y,Z),['hyp',bDiv(Y,F1,lambda),bDiv(Z,F2,lambda),'hyp'])
const reducedProof=obtainAll(flat(X,Y,Z,D,Q0),conj(...redF),apply('ei_factor_lambda_full_reduction',flat(A,B1,C,U,R)),
 unpack(redF,'hyp',witnesses(flat(X,Y,Z,D,Q0),pack(...redF.map(()=> 'hyp'),cXY,cXZ,cYZ,xnonzero,apply('ei_lambda_free_nonzero',flat(Y)),apply('ei_lambda_free_nonzero',flat(Z))))))
lemma('ei_descent_reduce',flat(A,B1,C,U,Q,R),[eNonzero(C),UnitE(U),CubeG(C,R),conj(...setupOutF)],reducedGoal,unpack(setupOutF,'hyp',reducedProof))
const factF=(A,B,P,U)=>[CubeG(B,P),UnitE(U),MulG(P,U,A)]
const cUX=factF(X,XB,XP,UX),cUY=factF(Y,YB,YP,UY),cUZ=factF(Z,ZB,ZP,UZ)
const dXB=apply('ei_cubeunit_base_divides',flat(XB,XP,UX,X))
const dYB=apply('ei_cubeunit_base_divides',flat(YB,YP,UY,Y))
const dZB=apply('ei_cubeunit_base_divides',flat(ZB,ZP,UZ,Z))
const ybFree=apply('ei_lambda_free_divisor',flat(YB,Y),[dYB,'hyp'])
const zbFree=apply('ei_lambda_free_divisor',flat(ZB,Z),[dZB,'hyp'])
const cb=apply('ei_coprime_div_right',flat(ZB,YB,Z),[apply('ei_coprime_div_left',flat(YB,Y,Z),['hyp',dYB]),dZB])
const newSolGoal=exists(flat(YB,Bn,Cn,Un,YP,Qn,Rn,k),conj(normG(Cn,k),lt(k,n),SolCore(YB,Bn,Cn,Un,YP,Qn,Rn)))
const normOut=conj(enorm(Cn),MulG(lambda,XB,Cn),normG(Cn,k),lt(k,n),eNonzero(Cn))
const lin1=eadd(em(omega,Y),em(W2,Z)),linR=eneg(em(L3,X)),newLin=eadd(em(em(omega,UY),YP),em(em(W2,UZ),ZP)),newR=em(eneg(UX),em(L3,XP))
const signOut=exists(flat(Bn,Un,Qn,Rn),SolCore(YB,Bn,Cn,Un,YP,Qn,Rn))
const normP=apply('ei_norm_graph_descent',flat(C,D,X,Y,Z,U,Q0,XB,XP,UX,n),['hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp',pack('hyp','hyp','hyp'),'hyp'])
const final=have(eNonzero(XB),apply('ei_ediv_nonzero_divisor',flat(XB,X),[dXB,'hyp']),have(neg(DivE(lambda,YB)),ybFree,have(neg(DivE(lambda,ZB)),zbFree,have(CopE(YB,ZB),cb,
 obtainAll(flat(Cn,k),normOut,normP,unpack([enorm(Cn),MulG(lambda,XB,Cn),normG(Cn,k),lt(k,n),eNonzero(Cn)],'hyp',
 have(DivE(lambda,Cn),witnesses(flat(XB),'hyp'),have(eeq(lin1,linR),apply('ei_factor_linear_quotients',flat(A,B1,X,Y,Z)),
 have(eeq(newLin,newR),apply('ei_linear_units_substitute',flat(X,Y,Z,XP,YP,ZP,UX,UY,UZ)),
 obtainAll(flat(Bn,Un,Qn,Rn),SolCore(YB,Bn,Cn,Un,YP,Qn,Rn),apply('ei_signed_unit_descent_solution',flat(XB,YB,ZB,Cn,XP,YP,ZP,UX,UY,UZ)),
 witnesses(flat(YB,Bn,Cn,Un,YP,Qn,Rn,k),pack('hyp','hyp','hyp'))))))))))))
const reducedStep=unpack([...redF,...redMore],'hyp',have(conj(CubeUnitG(X),CubeUnitG(Y),CubeUnitG(Z)),apply('ei_three_coprime_cube_graph',flat(X,Y,Z,D,U,Q0)),
 unpack([CubeUnitG(X),CubeUnitG(Y),CubeUnitG(Z)],'hyp',
 obtainAll(flat(XB,XP,UX),conj(...cUX),'hyp',unpack(cUX,'hyp',
 obtainAll(flat(YB,YP,UY),conj(...cUY),'hyp',unpack(cUY,'hyp',
 obtainAll(flat(ZB,ZP,UZ),conj(...cUZ),'hyp',unpack(cUZ,'hyp',final)))))))))
lemma('ei_descent_from_reduced',flat(A,B1,C,U,X,Y,Z,D,Q0,n),[eNonzero(C),UnitE(U),normG(C,n),conj(...redF,...redMore)],newSolGoal,reducedStep)
lemma('ei_generalized_flt3_descent',flat(A,B,C,U,P,Q,R,n),[SolCore(A,B,C,U,P,Q,R),normG(C,n)],newSolGoal,
 unpack(solF(A,B,C,U,P,Q,R),'hyp',obtainAll(flat(B1),conj(...setupOutF),apply('ei_descent_setup',flat(A,B,C,U,P,Q,R)),obtainAll(flat(X,Y,Z,D,Q0),conj(...redF,...redMore),apply('ei_descent_reduce',flat(A,B1,C,U,Q,R)),apply('ei_descent_from_reduced',flat(A,B1,C,U,X,Y,Z,D,Q0,n))))))
// Strong PA induction: no generalized solution exists at any natural norm.
const prop=n=>{const A0=ecode(),B0=ecode(),C0=ecode(),U0=ecode(),P0=ecode(),Q1=ecode(),R0=ecode();return every(flat(A0,B0,C0,U0,P0,Q1,R0),impl(SolCore(A0,B0,C0,U0,P0,Q1,R0),normG(C0,n),'bot'))}
const newProp=conj(normG(Cn,k),lt(k,n),SolCore(YB,Bn,Cn,Un,YP,Qn,Rn))
const ihProof=(ih,k,now)=>{const AA=ecode(),BB=ecode(),CC=ecode(),UU=ecode(),PP=ecode(),QQ=ecode(),RR=ecode();return invoke(flat(AA,BB,CC,UU,PP,QQ,RR),[SolCore(AA,BB,CC,UU,PP,QQ,RR),normG(CC,k)],'bot',flat(YB,Bn,Cn,Un,YP,Qn,Rn),[],ih(k,'hyp'))}
const induct=strongInduction(prop,(now,ih)=>gens(flat(A,B,C,U,P,Q,R),intros(2,obtainAll(flat(YB,Bn,Cn,Un,YP,Qn,Rn,k),conj(normG(Cn,k),lt(k,now),SolCore(YB,Bn,Cn,Un,YP,Qn,Rn)),
 apply('ei_generalized_flt3_descent',flat(A,B,C,U,P,Q,R,now)),unpack([normG(Cn,k),lt(k,now),SolCore(YB,Bn,Cn,Un,YP,Qn,Rn)],'hyp',ihProof(ih,k,now))))))
lemma('ei_generalized_flt3_impossible',[],[],all(n,prop(n)),induct)
// Logical composition split: first return the complete reduced factor state,
// then use the actual reduced-state one-step theorem. This preserves the exact
// generalized descent conclusion already bound to the strong induction task.
const setupReduced=exists(flat(B1,X,Y,Z,D,Q0),conj(...redF,...redMore))
lemma('ei_descent_setup_reduce',flat(A,B,C,U,P,Q,R),[SolCore(A,B,C,U,P,Q,R)],setupReduced,
 unpack(solF(A,B,C,U,P,Q,R),'hyp',
 obtainAll(flat(B1),conj(...setupOutF),apply('ei_descent_setup',flat(A,B,C,U,P,Q,R)),
 obtainAll(flat(X,Y,Z,D,Q0),conj(...redF,...redMore),apply('ei_descent_reduce',flat(A,B1,C,U,Q,R)),witnesses(flat(B1,X,Y,Z,D,Q0),'hyp')))))
const descentCombinedViaSplit=unpack(solF(A,B,C,U,P,Q,R),'hyp',obtainAll(flat(B1,X,Y,Z,D,Q0),conj(...redF,...redMore),apply('ei_descent_setup_reduce',flat(A,B,C,U,P,Q,R)),apply('ei_descent_from_reduced',flat(A,B1,C,U,X,Y,Z,D,Q0,n))))
lemma('ei_generalized_flt3_descent_split',flat(A,B,C,U,P,Q,R,n),[SolCore(A,B,C,U,P,Q,R),normG(C,n)],newSolGoal,descentCombinedViaSplit)
// Further mathematical split: extraction of explicitly certified cube/unit
// bases and coprimality is independent of the strict norm/sign descent.
const baseData=[...cUX,...cUY,...cUZ,eNonzero(XB),neg(DivE(lambda,YB)),neg(DivE(lambda,ZB)),CopE(YB,ZB),eeq(newLin,newR)]
const baseTuple=flat(XB,XP,UX,YB,YP,UY,ZB,ZP,UZ),extractGoal=exists(baseTuple,conj(...baseData))
const extraction=unpack([...redF,...redMore],'hyp',have(conj(CubeUnitG(X),CubeUnitG(Y),CubeUnitG(Z)),apply('ei_three_coprime_cube_graph',flat(X,Y,Z,D,U,Q0)),
 unpack([CubeUnitG(X),CubeUnitG(Y),CubeUnitG(Z)],'hyp',
 obtainAll(flat(XB,XP,UX),conj(...cUX),'hyp',unpack(cUX,'hyp',
 obtainAll(flat(YB,YP,UY),conj(...cUY),'hyp',unpack(cUY,'hyp',
 obtainAll(flat(ZB,ZP,UZ),conj(...cUZ),'hyp',unpack(cUZ,'hyp',
 have(eeq(lin1,linR),apply('ei_factor_linear_quotients',flat(A,B1,X,Y,Z)),
 witnesses(baseTuple,pack(...cUX.map(()=> 'hyp'),...cUY.map(()=> 'hyp'),...cUZ.map(()=> 'hyp'),
 apply('ei_ediv_nonzero_divisor',flat(XB,X),[dXB,'hyp']),ybFree,zbFree,cb,apply('ei_linear_units_substitute',flat(X,Y,Z,XP,YP,ZP,UX,UY,UZ))))))))))))))
lemma('ei_descent_extract_bases',flat(A,B1,C,U,X,Y,Z,D,Q0),[UnitE(U),conj(...redF,...redMore)],extractGoal,extraction)
const finish=unpack([...redF,...redMore],'hyp',unpack(baseData,'hyp',
 obtainAll(flat(Cn,k),normOut,normP,unpack([enorm(Cn),MulG(lambda,XB,Cn),normG(Cn,k),lt(k,n),eNonzero(Cn)],'hyp',
 have(DivE(lambda,Cn),witnesses(flat(XB),'hyp'),
 obtainAll(flat(Bn,Un,Qn,Rn),SolCore(YB,Bn,Cn,Un,YP,Qn,Rn),apply('ei_signed_unit_descent_solution',flat(XB,YB,ZB,Cn,XP,YP,ZP,UX,UY,UZ)),
 witnesses(flat(YB,Bn,Cn,Un,YP,Qn,Rn,k),pack('hyp','hyp','hyp'))))))))
const freshNewSolGoal=n=>{const A=ecode(),B=ecode(),C=ecode(),U=ecode(),P=ecode(),Q=ecode(),R=ecode(),k=v('fresh norm');return exists(flat(A,B,C,U,P,Q,R,k),conj(normG(C,k),lt(k,n),SolCore(A,B,C,U,P,Q,R)))}
lemma('ei_descent_finish_bases',flat(A,B1,C,U,X,Y,Z,D,Q0,n,XB,XP,UX,YB,YP,UY,ZB,ZP,UZ),[eNonzero(C),UnitE(U),normG(C,n),conj(...redF,...redMore),conj(...baseData)],freshNewSolGoal(n),finish)
lemma('ei_descent_from_reduced_split',flat(A,B1,C,U,X,Y,Z,D,Q0,n),[eNonzero(C),UnitE(U),normG(C,n),conj(...redF,...redMore)],newSolGoal,
 obtainAll(baseTuple,conj(...baseData),apply('ei_descent_extract_bases',flat(A,B1,C,U,X,Y,Z,D,Q0)),apply('ei_descent_finish_bases',flat(A,B1,C,U,X,Y,Z,D,Q0,n,XB,XP,UX,YB,YP,UY,ZB,ZP,UZ))))
// Existentially scoped finishing theorem: keeps the nine cube/unit witnesses
// internal instead of placing them under 36 additional leading forall binders.
lemma('ei_descent_finish_exists',flat(A,B1,C,U,X,Y,Z,D,Q0,n),[eNonzero(C),UnitE(U),normG(C,n),conj(...redF,...redMore),extractGoal],newSolGoal,
 obtainAll(baseTuple,conj(...baseData),'hyp',finish))
lemma('ei_descent_from_reduced_scoped',flat(A,B1,C,U,X,Y,Z,D,Q0,n),[eNonzero(C),UnitE(U),normG(C,n),conj(...redF,...redMore)],newSolGoal,
 have(extractGoal,apply('ei_descent_extract_bases',flat(A,B1,C,U,X,Y,Z,D,Q0)),apply('ei_descent_finish_exists',flat(A,B1,C,U,X,Y,Z,D,Q0,n))))
lemma('ei_descent_reduce_scoped',flat(A,B,C,U,P,Q,R),[SolCore(A,B,C,U,P,Q,R),setupGoal],setupReduced,
 unpack(solF(A,B,C,U,P,Q,R),'hyp',obtainAll(flat(B1),conj(...setupOutF),'hyp',obtainAll(flat(X,Y,Z,D,Q0),conj(...redF,...redMore),apply('ei_descent_reduce',flat(A,B1,C,U,Q,R)),witnesses(flat(B1,X,Y,Z,D,Q0),'hyp')))))
lemma('ei_descent_setup_reduce_scoped',flat(A,B,C,U,P,Q,R),[SolCore(A,B,C,U,P,Q,R)],setupReduced,
 have(setupGoal,apply('ei_descent_setup',flat(A,B,C,U,P,Q,R)),apply('ei_descent_reduce_scoped',flat(A,B,C,U,P,Q,R))))
