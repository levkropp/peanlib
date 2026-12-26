import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import {LF} from './eisenstein-factor-pair-helpers.mjs'
import {W2} from './eisenstein-lambda-powers.mjs'
import './eisenstein-coprime-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
const A=ecode(),B=ecode(),S=ecode(),T=ecode(),U=ecode(),P=ecode(),Q=ecode(),C=ecode(),D=ecode(),E=ecode(),F=ecode(),G=ecode(),H=ecode()
const em=emul,eref=X=>use('ei_eeq_refl',...flat(X)),F0=LF(0,A,B),F1=LF(1,A,B),F2=LF(2,A,B)
const qRaw=eadd(esub(em(A,A),em(A,B)),em(B,B)),qd=eadd(esub(S,U),T)
lemma('ei_four_term_reassoc',flat(C,D,E,F),[],eeq(eadd(eadd(C,D),eadd(E,F)),eadd(eadd(C,eadd(D,E)),F)),both('ring','ring'))
lemma('ei_emul_neg_right',flat(A,B),[],eeq(em(A,eneg(B)),eneg(em(A,B))),both('ring','ring'))
lemma('ei_neg_one_mul',flat(B),[],eeq(em(eneg(eone),B),eneg(B)),both('ring','ring'))
lemma('ei_omega_sum_neg_one',[],[],eeq(eadd(W2,omega),eneg(eone)),both('ring','ring'))
const oB=em(omega,B),wB=em(W2,B),aA=em(A,A),aW=em(A,wB),oA=em(oB,A),ow=em(oB,wB),aB=em(A,B),bB=em(B,B)
const quad1=eadd(em(A,F2),em(oB,F2)),quad2=eadd(eadd(aA,aW),eadd(oA,ow)),quad3=eadd(eadd(aA,eadd(aW,oA)),ow)
const quadExpand=eTrans(em(F1,F2),quad1,quad3,use('ei_eright_distrib',...flat(A,oB,F2)),
 eTrans(quad1,quad2,quad3,eAddCong(em(A,F2),eadd(aA,aW),em(oB,F2),eadd(oA,ow),use('ei_eleft_distrib',...flat(A,A,wB)),use('ei_eleft_distrib',...flat(oB,A,wB))),use('ei_four_term_reassoc',...flat(aA,aW,oA,ow))))
const rootSum=eadd(wB,oB),rsProd=em(eadd(W2,omega),B),negB=eneg(B)
const eRoots=eTrans(rootSum,rsProd,negB,eSym(rsProd,rootSum,use('ei_eright_distrib',...flat(W2,omega,B))),
 eTrans(rsProd,em(eneg(eone),B),negB,eMulCong(eadd(W2,omega),eneg(eone),B,B,use('ei_omega_sum_neg_one'),eref(B)),use('ei_neg_one_mul',...flat(B))))
const mid=eadd(aW,oA),mid2=eadd(aW,em(A,oB)),mid3=em(A,rootSum),negAB=eneg(aB)
const eMiddle=eTrans(mid,mid2,negAB,eAddCong(aW,aW,oA,em(A,oB),eref(aW),eComm(oB,A)),
 eTrans(mid2,mid3,negAB,eSym(mid3,mid2,use('ei_eleft_distrib',...flat(A,wB,oB))),eTrans(mid3,em(A,negB),negAB,eMulCong(A,A,rootSum,negB,eref(A),eRoots),use('ei_emul_neg_right',...flat(A,B)))))
const eLast=eTrans(ow,em(em(omega,W2),bB),bB,use('ei_emul_interchange',...flat(omega,B,W2,B)),
 eTrans(em(em(omega,W2),bB),em(eone,bB),bB,eMulCong(em(omega,W2),eone,bB,bB,use('ei_omega_inv'),eref(bB)),eTrans(em(eone,bB),em(bB,eone),bB,eComm(eone,bB),use('ei_emul_one',...flat(bB)))))
lemma('ei_factor_omega_pair',flat(A,B),[],eeq(em(F1,F2),qRaw),eTrans(em(F1,F2),quad3,qRaw,quadExpand,eAddCong(eadd(aA,mid),eadd(aA,negAB),ow,bB,eAddCong(aA,aA,mid,negAB,eref(aA),eMiddle),eLast)))
const normQuad=eAddCong(esub(em(A,A),em(A,B)),esub(S,U),em(B,B),T,eSubCong(em(A,A),S,em(A,B),U),'hyp')
lemma('ei_factor_pair_graph',flat(A,B,S,U,T),[MulG(A,A,S),MulG(A,B,U),MulG(B,B,T)],MulG(F1,F2,qd),eTrans(em(F1,F2),qRaw,qd,use('ei_factor_omega_pair',...flat(A,B)),normQuad))
const expr=(C,D,E)=>eadd(esub(C,D),E)
const sum6=eadd(expr(C,D,E),expr(F,G,H))
lemma('ei_six_term_cancel',flat(C,D,E,F,G,H),[eeq(D,F),eeq(E,G)],eeq(sum6,eadd(C,H)),
 eTrans(sum6,eadd(expr(C,F,G),expr(F,G,H)),eadd(C,H),eAddCong(expr(C,D,E),expr(C,F,G),expr(F,G,H),expr(F,G,H),eAddCong(esub(C,D),esub(C,F),E,G,eSubCong(C,C,D,F,eref(C),'hyp'),'hyp'),eref(expr(F,G,H))),both('ring','ring')))
const AS=em(A,S),AU=em(A,U),AT=em(A,T),BS=em(B,S),BU=em(B,U),BT=em(B,T)
const qexpand=X=>eTrans(em(X,qd),eadd(em(X,esub(S,U)),em(X,T)),expr(em(X,S),em(X,U),em(X,T)),use('ei_eleft_distrib',...flat(X,esub(S,U),T)),eAddCong(em(X,esub(S,U)),esub(em(X,S),em(X,U)),em(X,T),em(X,T),use('ei_emul_sub_left',...flat(X,S,U)),eref(em(X,T))))
const quadsum=eadd(em(A,qd),em(B,qd)),sumExp=eadd(expr(AS,AU,AT),expr(BS,BU,BT))
lemma('ei_factor_quadratic_distribute',flat(A,B,S,U,T),[eeq(AU,BS),eeq(AT,BU)],eeq(em(eadd(A,B),qd),eadd(AS,BT)),
 eTrans(em(eadd(A,B),qd),quadsum,eadd(AS,BT),use('ei_eright_distrib',...flat(A,B,qd)),eTrans(quadsum,sumExp,eadd(AS,BT),eAddCong(em(A,qd),expr(AS,AU,AT),em(B,qd),expr(BS,BU,BT),qexpand(A),qexpand(B)),apply('ei_six_term_cancel',flat(AS,AU,AT,BS,BU,BT)))))
const auEq=eTrans(AU,em(A,em(A,B)),BS,eMulCong(A,A,U,em(A,B),eref(A),eSym(em(A,B),U)),
 eTrans(em(A,em(A,B)),em(em(A,A),B),BS,eSym(em(em(A,A),B),em(A,em(A,B)),eAssoc(A,A,B)),eTrans(em(em(A,A),B),em(B,em(A,A)),BS,eComm(em(A,A),B),eMulCong(B,B,em(A,A),S,eref(B),'hyp'))))
const atEq=eTrans(AT,em(A,em(B,B)),BU,eMulCong(A,A,T,em(B,B),eref(A),eSym(em(B,B),T)),
 eTrans(em(A,em(B,B)),em(em(A,B),B),BU,eSym(em(em(A,B),B),em(A,em(B,B)),eAssoc(A,B,B)),eTrans(em(em(A,B),B),em(B,em(A,B)),BU,eComm(em(A,B),B),eMulCong(B,B,em(A,B),U,eref(B),'hyp'))))
const graphQuad=eTrans(em(eadd(A,B),qd),eadd(AS,BT),eadd(P,Q),apply('ei_factor_quadratic_distribute',flat(A,B,S,U,T),[auEq,atEq]),eAddCong(AS,P,BT,Q,
 eTrans(AS,em(S,A),P,eComm(A,S),'hyp'),eTrans(BT,em(T,B),Q,eComm(B,T),'hyp')))
lemma('ei_factor_quadratic_graph',flat(A,B,S,U,T,P,Q),[MulG(A,A,S),MulG(A,B,U),MulG(B,B,T),MulG(S,A,P),MulG(T,B,Q)],MulG(eadd(A,B),qd,eadd(P,Q)),graphQuad)
lemma('ei_factor_zero_root',flat(A,B),[],eeq(F0,eadd(A,B)),both('ring','ring'))
const prod=em(F0,em(F1,F2)),end=eadd(P,Q)
lemma('ei_factor_cube_sum_graph',flat(A,B,P,Q),[CubeG(A,P),CubeG(B,Q)],eeq(prod,end),
 obtainAll(flat(S),Cubes(A,S,P),'hyp',unpack([MulG(A,A,S),MulG(S,A,P)],'hyp',obtainAll(flat(T),Cubes(B,T,Q),'hyp',unpack([MulG(B,B,T),MulG(T,B,Q)],'hyp',
 normalizeE(em(A,B),U,unpack([enorm(U),MulG(A,B,U)],'hyp',
 eTrans(prod,em(eadd(A,B),qd),end,eMulCong(F0,eadd(A,B),em(F1,F2),qd,use('ei_factor_zero_root',...flat(A,B)),apply('ei_factor_pair_graph',flat(A,B,S,U,T))),apply('ei_factor_quadratic_graph',flat(A,B,S,U,T,P,Q))))))))))
