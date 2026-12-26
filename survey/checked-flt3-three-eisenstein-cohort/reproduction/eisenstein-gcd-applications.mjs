import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {BezE,EGcd} from './eisenstein-gcd-helpers.mjs'
import {CopE,LinE} from './eisenstein-coprime-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
const A=ecode(),B=ecode(),C=ecode(),G=ecode(),U=ecode(),V=ecode(),S=ecode(),T=ecode(),AN=ecode(),BN=ecode(),Q=ecode()
const [n,t]=vars('norm specialize')
const eref=X=>use('ei_eeq_refl',...flat(X)),L=LinE(A,B,U,V),Ln=LinE(AN,BN,U,V)
lemma('ei_bez_congr',flat(A,B,AN,BN,G),[BezE(A,B,G),eeq(A,AN),eeq(B,BN)],BezE(AN,BN,G),obtainAll(flat(U,V),eeq(L,G),'hyp',
 witnesses(flat(U,V),eTrans(Ln,L,G,eAddCong(emul(U,AN),emul(U,A),emul(V,BN),emul(V,B),eMulCong(U,U,AN,A,eref(U),eSym(A,AN)),eMulCong(V,V,BN,B,eref(V),eSym(B,BN))),'hyp'))))
const gcdGoal=(A,B)=>{const D=ecode();return exists(flat(D),EGcd(A,B,D))}
const gcdAt=(A,B,n)=>{
 const X=ecode(),Y=ecode(),k=v('normBound')
 const p=k=>every(flat(X,Y),impl(enorm(X),enorm(Y),normG(Y,k),gcdGoal(X,Y)))
 return invoke(flat(X,Y),[enorm(X),enorm(Y),normG(Y,n)],gcdGoal(X,Y),flat(A,B),[],spec(k,p(k),n,use('ei_gcd_bezout_exists')))
}
lemma('ei_gcd_any',flat(A,B),[],gcdGoal(A,B),normalizeE(A,AN,unpack([enorm(AN),eeq(A,AN)],'hyp',normalizeE(B,BN,unpack([enorm(BN),eeq(B,BN)],'hyp',normTotal(BN,n,
 obtainAll(flat(G),EGcd(AN,BN,G),gcdAt(AN,BN,n),unpack([enorm(G),DivE(G,AN),DivE(G,BN),BezE(AN,BN,G)],'hyp',
 witnesses(flat(G),pack('hyp',apply('ei_ediv_right_congr',flat(G,AN,A),['hyp',eSym(A,AN)]),apply('ei_ediv_right_congr',flat(G,BN,B),['hyp',eSym(B,BN)]),apply('ei_bez_congr',flat(AN,BN,A,B,G),['hyp',eSym(A,AN),eSym(B,BN)])))))))))))
const L1=emul(U,A),L2=emul(V,B),Lsum=eadd(L1,L2),S1=emul(L1,Q),S2=emul(L2,Q)
const NewLin=LinE(A,B,emul(U,Q),emul(V,Q))
const eProd=eTrans(NewLin,eadd(S1,S2),eone,eAddCong(emul(emul(U,Q),A),S1,emul(emul(V,Q),B),S2,
 use('ei_emul_rotate',...flat(U,Q,A)),use('ei_emul_rotate',...flat(V,Q,B))),
 eTrans(eadd(S1,S2),emul(Lsum,Q),eone,eSym(emul(Lsum,Q),eadd(S1,S2),use('ei_eright_distrib',...flat(L1,L2,Q))),
 eTrans(emul(Lsum,Q),emul(G,Q),eone,eMulCong(Lsum,G,Q,Q,'hyp',eref(Q)),'hyp')))
lemma('ei_bezout_unit',flat(A,B,G),[BezE(A,B,G),UnitE(G)],CopE(A,B),obtainAll(flat(U,V),eeq(Lsum,G),'hyp',obtainAll(flat(Q),eeq(emul(G,Q),eone),'hyp',witnesses(flat(emul(U,Q),emul(V,Q)),eProd))))
const BC=emul(B,C),cg=CopE(G,B)
lemma('ei_coprime_mul_gcd',flat(A,B,C),[CopE(A,B),CopE(A,C)],CopE(A,BC),
 obtainAll(flat(G),EGcd(A,BC,G),apply('ei_gcd_any',flat(A,BC)),unpack([enorm(G),DivE(G,A),DivE(G,BC),BezE(A,BC,G)],'hyp',
 have(cg,apply('ei_coprime_div_left',flat(G,A,B)),
 have(DivE(G,C),apply('ei_coprime_cancel',flat(G,B,C)),
 have(UnitE(G),apply('ei_ediv_lin',flat(G,A,C,eone)),
 apply('ei_bezout_unit',flat(A,BC,G))))))))
