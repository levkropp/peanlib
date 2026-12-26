import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import {units,UnitSet,UnitG,orList,altProof,splitAlt} from './eisenstein-unit-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import './eisenstein-coprime-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
const A=ecode(),B=ecode(),C=ecode(),AN=ecode(),BN=ecode(),U=ecode(),V=ecode(),[n,m]=vars('norm n and m')
const [a,b]=A,[c,d]=B
const eref=X=>use('ei_eeq_refl',...flat(X)),nzEq=(A,B,h='hyp')=>intro(mp(eeq(A,ezero),'hyp',eTrans(A,B,ezero,h,'hyp')))
const mulNonzero=neg(eq(mul(n,m),0))
const AB=emul(A,B),AC=emul(A,C),BC=esub(B,C),ABC=emul(A,BC)
const sub0=eeq(esub(AB,AC),ezero),prodZero=eeq(ABC,ezero),ABN=emul(AN,BN)
const normZero=normG(ezero,0)
lemma('ei_eeq_sub_zero',flat(A,B),[eeq(esub(A,B),ezero)],eeq(A,B),
 unpack([ieq(isub(a,c),i0),ieq(isub(b,d),i0)],'hyp',both(via(ieq(isub(a,c),i0)[1],'ring',ieq(isub(a,c),i0)[2],'hyp','ring'),via(ieq(isub(b,d),i0)[1],'ring',ieq(isub(b,d),i0)[2],'hyp','ring'))))
lemma('ei_esub_zero_reverse',flat(A,B),[eeq(A,B)],eeq(esub(A,B),ezero),eTrans(esub(A,B),esub(B,B),ezero,eSubCong(A,B,B,B,'hyp',eref(B)),both('ring','ring')))
lemma('ei_enz_congr',flat(A,B),[eNonzero(A),eeq(A,B)],eNonzero(B),nzEq(A,B))
lemma('ei_domain_cancel',flat(A,B,C),[eNonzero(A),eeq(AB,AC)],eeq(B,C),have(prodZero,
 eTrans(ABC,esub(AB,AC),ezero,use('ei_emul_sub_left',...flat(A,B,C)),apply('ei_esub_zero_reverse',flat(AB,AC))),
 normalizeE(A,AN,unpack([enorm(AN),eeq(A,AN)],'hyp',
 normalizeE(BC,BN,unpack([enorm(BN),eeq(BC,BN)],'hyp',
 normTotal(AN,n,normTotal(BN,m,have(lt(0,n),normPos(AN,n,'hyp','hyp',apply('ei_enz_congr',flat(A,AN))),
 have(eeq(ABN,ezero),eTrans(ABN,ABC,ezero,eMulCong(AN,A,BN,BC,eSym(A,AN),eSym(BC,BN)),'hyp'),
 have(eq(0,mul(n,m)),normProduct(AN,BN,ezero,n,m,0,'hyp','hyp','hyp','ring'),
 have(eq(m,0),['dne',intro(mp(eq(0,mul(n,m)),ne(0,mul(n,m),posMul(n,m,'hyp',pos(m))),'hyp'))],
 apply('ei_eeq_sub_zero',flat(B,C),[eTrans(BC,BN,ezero,'hyp',apply('ei_norm_zero_imp',flat(BN),['hyp',change(t=>normG(BN,t),m,0,'hyp','hyp')]))])))))))))))))
lemma('ei_domain_no_zero_product',flat(A,B),[eNonzero(A),eNonzero(B)],eNonzero(AB),intro(mp(eeq(B,ezero),'hyp',apply('ei_domain_cancel',flat(A,B,ezero),['hyp',eTrans(AB,ezero,emul(A,ezero),'hyp',eSym(emul(A,ezero),ezero,use('ei_emul_zero',...flat(A))))]))))
export const UnitE=A=>DivE(A,eone)
lemma('ei_unit_to_normal_inverse',flat(A),[UnitE(A)],UnitG(A),obtainAll(flat(U),eeq(emul(A,U),eone),'hyp',normalizeE(U,V,unpack([enorm(V),eeq(U,V)],'hyp',
 witnesses(flat(V),both('hyp',eTrans(emul(A,V),emul(A,U),eone,eMulCong(A,A,V,U,eref(A),eSym(U,V)),'hyp')))))))
lemma('ei_unit_congr',flat(A,B),[UnitE(A),eeq(A,B)],UnitE(B),obtainAll(flat(U),eeq(emul(A,U),eone),'hyp',witnesses(flat(U),eTrans(emul(B,U),emul(A,U),eone,eMulCong(B,A,U,U,eSym(A,B),eref(U)),'hyp'))))
lemma('ei_unit_nonzero',flat(A),[UnitE(A)],eNonzero(A),intro(obtainAll(flat(U),eeq(emul(A,U),eone),'hyp',have(eeq(ezero,eone),
 eTrans(ezero,emul(ezero,U),eone,eSym(emul(ezero,U),ezero,eTrans(emul(ezero,U),emul(U,ezero),ezero,eComm(ezero,U),use('ei_emul_zero',...flat(U)))),eTrans(emul(ezero,U),emul(A,U),eone,eMulCong(ezero,A,U,U,eSym(A,ezero),eref(U)),'hyp')),
 mp(eq(0,1),ne(0,1,witness(0)),via(ieq(ezero[0],eone[0])[1],'ring',ieq(ezero[0],eone[0])[2],left(ieq(ezero[1],eone[1])),'ring'))))))
lemma('ei_unit_general_classification',flat(A),[UnitE(A)],UnitSet(A),normalizeE(A,AN,unpack([enorm(AN),eeq(A,AN)],'hyp',have(UnitE(AN),apply('ei_unit_congr',flat(A,AN)),have(UnitG(AN),apply('ei_unit_to_normal_inverse',flat(AN)),
 splitAlt(units.map(u=>eeq(AN,u)),UnitSet(A),i=>altProof(units.map(u=>eeq(A,u)),i,eTrans(A,AN,units[i])),apply('ei_unit_classification',flat(AN))))))))
// Mutual divisibility of nonzero associates provides an explicit unit quotient.
