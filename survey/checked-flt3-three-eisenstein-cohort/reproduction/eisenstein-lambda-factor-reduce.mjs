import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import './eisenstein-lambda-prime-helpers.mjs'
import {L2,L3,L4,L6,W2} from './eisenstein-lambda-powers.mjs'
import {LF} from './eisenstein-factor-pair-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import './eisenstein-rotate-solution.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {ne} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
const A=ecode(),B=ecode(),C=ecode(),D=ecode(),S=ecode(),T=ecode(),U=ecode(),V=ecode(),Q=ecode(),R=ecode(),em=emul
const eref=X=>use('ei_eeq_refl',...flat(X))
const divRight=(D,A,B,h='hyp',k='hyp')=>apply('ei_ediv_right_congr',flat(D,A,B),[h,k])
const dtrans=(D,A,B,h='hyp',k='hyp')=>apply('ei_ediv_trans',flat(D,A,B),[h,k])
const p=[eone,lambda,L2,L3,L4]
for(let j=1;j<=4;j++){
 lemma('ei_lpow_step_'+j,[],[],eeq(em(lambda,p[j-1]),p[j]),both('ring','ring'))
 if(j>1)lemma('ei_lambda_div_lpow_'+j,[],[],DivE(lambda,p[j]),witnesses(flat(p[j-1]),use('ei_lpow_step_'+j)))
}
const AB=em(A,B),lambdaA=em(lambda,A),lambdaS=em(lambda,S)
lemma('ei_lambda_no_div_product',flat(A,B),[neg(DivE(lambda,A)),neg(DivE(lambda,B))],neg(DivE(lambda,AB)),intro(mp(DivE(lambda,B),'hyp',mp(neg(DivE(lambda,A)),apply('ei_lambda_prime',flat(A,B)),'hyp'))))
lemma('ei_lambda_cancel_div_1',flat(A,B),[DivE(lambda,AB),neg(DivE(lambda,B))],DivE(lambda,A),['dne',intro(mp(DivE(lambda,B),'hyp',mp(neg(DivE(lambda,A)),apply('ei_lambda_prime',flat(A,B)),'hyp')))])
for(let j=2;j<=4;j++){
 const Lj=p[j],Pk=p[j-1],LQ=em(Lj,Q),SB=em(S,B),PS=em(Pk,Q)
 const lambdaEq=eTrans(em(lambda,PS),em(em(lambda,Pk),Q),em(lambda,SB),eSym(em(em(lambda,Pk),Q),em(lambda,PS),eAssoc(lambda,Pk,Q)),
 eTrans(em(em(lambda,Pk),Q),LQ,em(lambda,SB),eMulCong(em(lambda,Pk),Lj,Q,Q,use('ei_lpow_step_'+j),eref(Q)),
 eTrans(LQ,AB,em(lambda,SB),'hyp',eTrans(AB,em(lambdaS,B),em(lambda,SB),eMulCong(A,lambdaS,B,B,eSym(lambdaS,A),eref(B)),eAssoc(lambda,S,B)))))
 const recover=obtainAll(flat(T),eeq(em(Pk,T),S),'hyp',witnesses(flat(T),eTrans(em(Lj,T),em(em(lambda,Pk),T),A,eMulCong(Lj,em(lambda,Pk),T,T,eSym(em(lambda,Pk),Lj,use('ei_lpow_step_'+j)),eref(T)),eTrans(em(em(lambda,Pk),T),em(lambda,em(Pk,T)),A,eAssoc(lambda,Pk,T),eTrans(em(lambda,em(Pk,T)),lambdaS,A,eMulCong(lambda,lambda,em(Pk,T),S,eref(lambda),'hyp'),'hyp')))))
 lemma('ei_lambda_cancel_div_'+j,flat(A,B),[DivE(Lj,AB),neg(DivE(lambda,B))],DivE(Lj,A),
 have(DivE(lambda,AB),dtrans(lambda,Lj,AB,use('ei_lambda_div_lpow_'+j),'hyp'),
 have(DivE(lambda,A),apply('ei_lambda_cancel_div_1',flat(A,B)),obtainAll(flat(S),eeq(lambdaS,A),'hyp',obtainAll(flat(Q),eeq(LQ,AB),'hyp',
 have(DivE(Pk,SB),witnesses(flat(Q),apply('ei_domain_cancel',flat(lambda,PS,SB),[use('ei_lambda_nonzero'),lambdaEq])),
 have(DivE(Pk,S),apply('ei_lambda_cancel_div_'+(j-1),flat(S,B)),recover)))))))
}
const L2Q=em(L2,Q),lambdaQ=em(lambda,Q)
lemma('ei_lambda_square_div_lambda_cancel',flat(A),[DivE(L2,lambdaA)],DivE(lambda,A),obtainAll(flat(Q),eeq(L2Q,lambdaA),'hyp',
 witnesses(flat(Q),apply('ei_domain_cancel',flat(lambda,lambdaQ,A),[use('ei_lambda_nonzero'),eTrans(em(lambda,lambdaQ),em(em(lambda,lambda),Q),lambdaA,eSym(em(em(lambda,lambda),Q),em(lambda,lambdaQ),eAssoc(lambda,lambda,Q)),eTrans(em(em(lambda,lambda),Q),L2Q,lambdaA,eMulCong(em(lambda,lambda),L2,Q,Q,use('ei_lpow_step_2'),eref(Q)),'hyp'))]))))
const UV=[i1,i1],F0=LF(0,A,B),F1=LF(1,A,B),F2=LF(2,A,B)
lemma('ei_unit_plus_omega',[],[],UnitE(UV),witnesses(flat(eneg(omega)),both('ring','ring')))
for(const [j,K] of [[1,B],[2,em(UV,B)]]){
 const Fj=LF(j,A,B),lamK=em(lambda,K),fSum=eadd(F0,lamK)
 lemma('ei_factor_lambda_step_'+j,flat(A,B),[],eeq(fSum,Fj),both('ring','ring'))
 const dF0=dtrans(lambda,L2,F0,use('ei_lambda_div_lpow_2'),'hyp'),dK=apply('ei_ediv_mul_right',flat(lambda,lambda,K),[use('ei_ediv_refl',...flat(lambda))])
 lemma('ei_factor_lambda_div_'+j,flat(A,B),[DivE(L2,F0)],DivE(lambda,Fj),divRight(lambda,fSum,Fj,apply('ei_ediv_add',flat(lambda,F0,lamK),[dF0,dK]),use('ei_factor_lambda_step_'+j,...flat(A,B))))
 const negK=j===1?'hyp':apply('ei_unit_left_lambda_free',flat(UV,B),[use('ei_unit_plus_omega'),'hyp'])
 const fromQuot=obtainAll(flat(T),eeq(em(lambda,T),U),'hyp',witnesses(flat(T),eTrans(em(L2,T),em(em(lambda,lambda),T),Fj,eMulCong(L2,em(lambda,lambda),T,T,eSym(em(lambda,lambda),L2,use('ei_lpow_step_2')),eref(T)),
 eTrans(em(em(lambda,lambda),T),em(lambda,em(lambda,T)),Fj,eAssoc(lambda,lambda,T),eTrans(em(lambda,em(lambda,T)),em(lambda,U),Fj,eMulCong(lambda,lambda,em(lambda,T),U,eref(lambda),'hyp'),'hyp')))))
 const dDiff=divRight(L2,esub(Fj,F0),lamK,apply('ei_ediv_sub',flat(L2,Fj,F0)),
 eTrans(esub(Fj,F0),esub(fSum,F0),lamK,eSubCong(Fj,fSum,F0,F0,eSym(fSum,Fj,use('ei_factor_lambda_step_'+j,...flat(A,B))),eref(F0)),both('ring','ring')))
 lemma('ei_factor_lambda_quotient_free_'+j,flat(A,B,U),[DivE(L2,F0),neg(DivE(lambda,B)),eeq(em(lambda,U),Fj)],neg(DivE(lambda,U)),
 intro(have(DivE(L2,Fj),fromQuot,have(DivE(L2,lamK),dDiff,mp(DivE(lambda,K),negK,apply('ei_lambda_square_div_lambda_cancel',flat(K)))))))
}
