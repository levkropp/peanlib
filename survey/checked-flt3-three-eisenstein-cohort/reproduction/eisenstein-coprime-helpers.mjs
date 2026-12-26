import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {BezE,EGcd} from './eisenstein-gcd-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
export const CopE=(A,B)=>BezE(A,B,eone)
export const LinE=(A,B,U,V)=>eadd(emul(U,A),emul(V,B))
const A=ecode(),B=ecode(),C=ecode(),D=ecode(),G=ecode(),U=ecode(),V=ecode(),S=ecode(),T=ecode(),R=ecode(),Q=ecode()
const [n,m]=vars('norm n'),UA=emul(U,A),VB=emul(V,B),SA=emul(S,A),TC=emul(T,C),L1=eadd(UA,VB),L2=eadd(SA,TC)
const em=(X,Y)=>emul(X,Y)
lemma('ei_eeq_refl',flat(A),[],eeq(A,A),both('ring','ring'))
const eref=X=>use('ei_eeq_refl',...flat(X))
lemma('ei_eright_distrib',flat(A,B,C),[],eeq(em(eadd(A,B),C),eadd(em(A,C),em(B,C))),both('ring','ring'))
lemma('ei_emul_rotate',flat(A,B,C),[],eeq(em(em(A,B),C),em(em(A,C),B)),
 eTrans(em(em(A,B),C),em(A,em(B,C)),em(em(A,C),B),eAssoc(A,B,C),eTrans(em(A,em(B,C)),em(A,em(C,B)),em(em(A,C),B),eMulCong(A,A,em(B,C),em(C,B),eref(A),eComm(B,C)),eSym(em(em(A,C),B),em(A,em(C,B)),eAssoc(A,C,B)))))
const rot=(A,B,C)=>use('ei_emul_rotate',...flat(A,B,C))
const distribR=(A,B,C)=>use('ei_eright_distrib',...flat(A,B,C))
const distribL=(A,B,C)=>use('ei_eleft_distrib',...flat(A,B,C))
lemma('ei_ediv_mul_left',flat(D,A,B),[DivE(D,A)],DivE(D,em(B,A)),apply('ei_ediv_right_congr',flat(D,em(A,B),em(B,A)),[apply('ei_ediv_mul_right',flat(D,A,B)),eComm(A,B)]))
lemma('ei_ediv_trans',flat(D,A,B),[DivE(D,A),DivE(A,B)],DivE(D,B),obtainAll(flat(Q),eeq(em(A,Q),B),'hyp',apply('ei_ediv_right_congr',flat(D,em(A,Q),B),[apply('ei_ediv_mul_right',flat(D,A,Q)),'hyp'])))
lemma('ei_ediv_lin',flat(D,A,B,G),[DivE(D,A),DivE(D,B),BezE(A,B,G)],DivE(D,G),obtainAll(flat(U,V),eeq(L1,G),'hyp',
 apply('ei_ediv_right_congr',flat(D,L1,G),[apply('ei_ediv_add',flat(D,UA,VB),[apply('ei_ediv_mul_left',flat(D,A,U)),apply('ei_ediv_mul_left',flat(D,B,V))]),'hyp'])))
lemma('ei_coprime_sym',flat(A,B),[CopE(A,B)],CopE(B,A),obtainAll(flat(U,V),eeq(L1,eone),'hyp',witnesses(flat(V,U),eTrans(LinE(B,A,V,U),L1,eone,use('ei_eadd_comm',...flat(VB,UA)),'hyp'))))
lemma('ei_coprime_div_left',flat(D,A,B),[CopE(A,B),DivE(D,A)],CopE(D,B),obtainAll(flat(Q),eeq(em(D,Q),A),'hyp',obtainAll(flat(U,V),eeq(L1,eone),'hyp',
 witnesses(flat(em(U,Q),V),eTrans(LinE(D,B,em(U,Q),V),L1,eone,eAddCong(em(em(U,Q),D),UA,VB,VB,
 eTrans(em(em(U,Q),D),em(em(U,D),Q),UA,rot(U,Q,D),eTrans(em(em(U,D),Q),em(U,em(D,Q)),UA,eAssoc(U,D,Q),eMulCong(U,U,em(D,Q),A,eref(U),'hyp'))),eref(VB)),'hyp')))))
const coprimeMulLeft=em(VB,L2),coprimeMulExpand=eadd(em(VB,SA),em(VB,TC))
const f1=em(VB,S),f2=em(V,T),bc=em(B,C),p1=em(f1,A),p2=em(f2,bc)
const w1=eSym(em(VB,L2),VB,eTrans(em(VB,L2),em(VB,eone),VB,eMulCong(VB,VB,L2,eone,eref(VB),'hyp'),use('ei_emul_one',...flat(VB))))
const w2=eTrans(em(VB,SA),p1,p1,eSym(p1,em(VB,SA),eAssoc(VB,S,A)),eref(p1))
const w3=use('ei_emul_interchange',...flat(V,B,T,C))
const w4=eSym(em(eadd(U,f1),A),eadd(UA,p1),distribR(U,f1,A))
const LinNew=LinE(A,bc,eadd(U,f1),f2),LinMid=eadd(UA,eadd(p1,p2))
const linEq=eTrans(L1,eadd(UA,coprimeMulLeft),LinNew,eAddCong(UA,UA,VB,coprimeMulLeft,eref(UA),w1),
 eTrans(eadd(UA,coprimeMulLeft),eadd(UA,coprimeMulExpand),LinNew,eAddCong(UA,UA,coprimeMulLeft,coprimeMulExpand,eref(UA),distribL(VB,SA,TC)),
 eTrans(eadd(UA,coprimeMulExpand),LinMid,LinNew,eAddCong(UA,UA,coprimeMulExpand,eadd(p1,p2),eref(UA),eAddCong(em(VB,SA),p1,em(VB,TC),p2,w2,w3)),
 eTrans(LinMid,eadd(eadd(UA,p1),p2),LinNew,eSym(eadd(eadd(UA,p1),p2),LinMid,use('ei_eadd_assoc',...flat(UA,p1,p2))),eAddCong(eadd(UA,p1),em(eadd(U,f1),A),p2,p2,w4,eref(p2))))))
lemma('ei_coprime_mul',flat(A,B,C),[CopE(A,B),CopE(A,C)],CopE(A,bc),obtainAll(flat(U,V),eeq(L1,eone),'hyp',obtainAll(flat(S,T),eeq(L2,eone),'hyp',witnesses(flat(eadd(U,f1),f2),eTrans(LinNew,L1,eone,eSym(L1,LinNew,linEq),'hyp')))))
const UC=em(UA,C),VC=em(VB,C),combined=eadd(UC,VC),BC=em(B,C)
const vd=apply('ei_ediv_mul_left',flat(A,BC,V))
const divVC=apply('ei_ediv_right_congr',flat(A,em(V,BC),VC),[vd,eSym(VC,em(V,BC),eAssoc(V,B,C))])
const divUC=apply('ei_ediv_mul_right',flat(A,UA,C),[apply('ei_ediv_mul_left',flat(A,A,U),[use('ei_ediv_refl',...flat(A))])])
const eqCombined=eTrans(combined,em(L1,C),C,eSym(em(L1,C),combined,distribR(UA,VB,C)),
 eTrans(em(L1,C),em(eone,C),C,eMulCong(L1,eone,C,C,'hyp',eref(C)),both('ring','ring')))
lemma('ei_coprime_cancel',flat(A,B,C),[CopE(A,B),DivE(A,BC)],DivE(A,C),obtainAll(flat(U,V),eeq(L1,eone),'hyp',
 apply('ei_ediv_right_congr',flat(A,combined,C),[apply('ei_ediv_add',flat(A,UC,VC),[divUC,divVC]),eqCombined])))
lemma('ei_coprime_div_right',flat(D,A,B),[CopE(A,B),DivE(D,B)],CopE(A,D),apply('ei_coprime_sym',flat(D,A),[apply('ei_coprime_div_left',flat(D,B,A),[apply('ei_coprime_sym',flat(A,B)),'hyp'])]))
