import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import {iRoundTotal} from './eisenstein-round-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
const A=ecode(),B=ecode(),C=ecode(),S=ecode(),Q=ecode(),E=ecode(),R=ecode(),[n,m,k]=vars('norm divisor, remainder product')
const [a,b]=A,[q1,q2]=Q,[e1,e2]=E
const bound=(n,E)=>le(mul(2,imag(E)),n)
const roundCoord=(A,n,Q,E)=>conj(inorm(Q),inorm(E),bound(n,E),ieq(A,iadd(imul(iN(n),Q),E)))
const roundE=(A,n,Q,E)=>conj(enorm(Q),enorm(E),bound(n,E[0]),bound(n,E[1]),eeq(A,eadd(emul(escalar(iN(n)),Q),E)))
const goal=exists(flat(Q,E),roundE(A,n,Q,E)),nQ=emul(escalar(iN(n)),Q),nQE=eadd(nQ,E)
const eq1=iTrans(a,iadd(imul(iN(n),q1),e1),nQE[0],'hyp','ring'),eq2=iTrans(b,iadd(imul(iN(n),q2),e2),nQE[1],'hyp','ring')
lemma('ei_coordinate_round',flat(A,n),[lt(0,n)],goal,iRoundTotal(a,n,q1,e1,unpack([inorm(q1),inorm(e1),bound(n,e1),ieq(a,iadd(imul(iN(n),q1),e1))],'hyp',
 iRoundTotal(b,n,q2,e2,unpack([inorm(q2),inorm(e2),bound(n,e2),ieq(b,iadd(imul(iN(n),q2),e2))],'hyp',
 witnesses(flat(Q,E),pack(both('hyp','hyp'),both('hyp','hyp'),'hyp','hyp',both(eq1,eq2))))))))
export const eRoundTotal=(A,n,Q,E,body)=>obtainAll(flat(Q,E),roundE(A,n,Q,E),apply('ei_coordinate_round',flat(A,n)),body)
lemma('ei_esub_mul',flat(A,B,C),[],eeq(emul(esub(A,B),C),esub(emul(A,C),emul(B,C))),both('ring','ring'))
lemma('ei_scalar_eq_congr',flat(a,b),[ieq(a,b)],eeq(escalar(a),escalar(b)),both('hyp','ring'))
const conjB=econj(B),BQ=emul(B,Q),AA=emul(A,conjB),BB=emul(B,conjB),QB=emul(BQ,conjB),QBrev=emul(emul(B,conjB),Q)
const nElem=escalar(iN(n)),nRaw=escalar(enraw(B)),EQ=emul(nElem,Q)
const assocSwap=eTrans(QB,emul(B,emul(Q,conjB)),QBrev,eAssoc(B,Q,conjB),
 eTrans(emul(B,emul(Q,conjB)),emul(B,emul(conjB,Q)),QBrev,eMulCong(B,B,emul(Q,conjB),emul(conjB,Q),eRefl(B),eComm(Q,conjB)),
 eSym(QBrev,emul(B,emul(conjB,Q)),eAssoc(B,conjB,Q))))
const bnEq=eTrans(BB,nRaw,nElem,use('ei_econj_norm',...flat(B)),apply('ei_scalar_eq_congr',flat(enraw(B),iN(n))))
lemma('ei_euclid_conj_product',flat(B,Q,n),[normG(B,n)],eeq(QB,EQ),eTrans(QB,QBrev,EQ,assocSwap,eMulCong(BB,nElem,Q,Q,bnEq,eRefl(Q))))
const RR=esub(A,BQ),EE=esub(AA,EQ),rawRConj=emul(RR,conjB)
lemma('ei_euclid_round_identity',flat(A,B,Q,n),[normG(B,n)],eeq(rawRConj,EE),
 eTrans(rawRConj,esub(AA,QB),EE,use('ei_esub_mul',...flat(A,BQ,conjB)),
 eSubCong(AA,AA,QB,EQ,eRefl(AA),apply('ei_euclid_conj_product',flat(B,Q,n)))))
const rawSC=emul(A,conjB),SC=esub(S,EQ)
lemma('ei_euclid_graph_identity',flat(A,B,S,Q,E,R,n),[normG(B,n),eeq(rawSC,S),eeq(S,eadd(EQ,E)),eeq(RR,R)],eeq(emul(R,conjB),E),
 eTrans(emul(R,conjB),rawRConj,E,eMulCong(R,RR,conjB,conjB,eSym(RR,R),eRefl(conjB)),
 eTrans(rawRConj,EE,E,apply('ei_euclid_round_identity',flat(A,B,Q,n)),
 eTrans(EE,SC,E,eSubCong(rawSC,S,EQ,EQ,'hyp',eRefl(EQ)),
 eTrans(SC,esub(eadd(EQ,E),EQ),E,eSubCong(S,eadd(EQ,E),EQ,EQ,'hyp',eRefl(EQ)),both('ring','ring'))))))
const division=conj(enorm(Q),enorm(R),eeq(A,eadd(BQ,R)),normG(R,m),lt(m,n))
const divGoal=exists(flat(Q,R,m),division)
const normConj=iTrans(enraw(conjB),enraw(B),iN(n),'ring','hyp') // replace name below
const divProof=normalizeE(rawSC,S,unpack([enorm(S),eeq(rawSC,S)],'hyp',
 eRoundTotal(S,n,Q,E,unpack([enorm(Q),enorm(E),bound(n,E[0]),bound(n,E[1]),eeq(S,eadd(EQ,E))],'hyp',
 normalizeE(RR,R,unpack([enorm(R),eeq(RR,R)],'hyp',
 normTotal(R,m,normTotal(E,k,have(normG(conjB,n),normConj,
 have(eeq(emul(R,conjB),E),apply('ei_euclid_graph_identity',flat(A,B,S,Q,E,R,n)),
 have(eq(k,mul(m,n)),normProduct(R,conjB,E,m,n,k),
 have(lt(k,mul(n,n)),apply('ei_norm_round_strict',flat(E,k,n)),
 witnesses(flat(Q,R,m),pack('hyp','hyp',
 eTrans(A,eadd(BQ,RR),eadd(BQ,R),both('ring','ring'),eAddCong(BQ,BQ,RR,R,eRefl(BQ),'hyp')),'hyp',
 cancelMulLt(m,n,n,convert(s(mul(m,n)),mul(n,n),s(k),mul(n,n),'hyp',rw(mul(m,n),k,sym(),'ring')))))))))))))))))
lemma('ei_euclidean_division',flat(A,B,n),[enorm(A),enorm(B),normG(B,n),lt(0,n)],divGoal,divProof)
