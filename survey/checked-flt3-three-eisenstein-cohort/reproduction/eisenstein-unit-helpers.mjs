import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iNormEq,eNormEq,iRefl,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,normCong,normalizeI,normalizeE,omega,lambda} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
import {either,divides as dvd} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
const A=icode(),B=icode(),D=icode(),[ap,an]=A,[bp,bn]=B,[dp,dn]=D,X=[A,B],Y=ecode()
export const units=[eone,eneg(eone),omega,eneg(omega),[i1,i1],[ineg(i1),ineg(i1)]]
export const orList=xs=>xs.reduceRight((b,a)=>either(a,b))
export const altProof=(xs,i,p)=>xs.length===1?p:i===0?intro(absurd(mp(xs[0],'hyp',p))):intro(altProof(xs.slice(1),i-1,p))
export const splitAlt=(xs,goal,cb,source='hyp',idx=0)=>xs.length===1?have(xs[0],source,cb(idx)):
 have(orList(xs),source,cases(goal,xs[0],cb(idx),splitAlt(xs.slice(1),goal,cb,mp(neg(xs[0]),'hyp','hyp'),idx+1)))
export const UnitSet=X=>orList(units.map(u=>eeq(X,u)))
export const UnitG=X=>{const Y=ecode();return exists(flat(Y),and(enorm(Y),eeq(emul(X,Y),eone)))}
const sq=x=>mul(x,x)
const leAddR=(a,b)=>convert(a,add(a,b),add(a,0),add(a,b),plus(a,a,0,b,refl(a),zero(b)))
const leAddL=(a,b)=>convert(b,add(a,b),add(0,b),add(a,b),plus(0,a,b,b,zero(a),refl(b)))
const cp0=and(eq(ap,0),eq(an,0)),cp1=and(eq(ap,1),eq(an,0)),cm1=and(eq(ap,0),eq(an,1))
const smallSet=A=>[and(eq(A[0],0),eq(A[1],0)),and(eq(A[0],1),eq(A[1],0)),and(eq(A[0],0),eq(A[1],1))]
const smallA=orList(smallSet(A))
const pLE=trans(ap,imag(A),1,leAddR(ap,an),'hyp')
const nLE=trans(an,imag(A),1,leAddL(ap,an),'hyp')
const nzP=eqLE(ap,1,pLE,pos(ap)),nzN=eqLE(an,1,nLE,pos(an))
const normalSplit=use('signed_nonzero_negative_forces_zero_positive',ap,an) // same law also applies after swapping
const pz=apply('signed_nonzero_negative_forces_zero_positive',[an,ap],[via(mul(ap,an),'ring','hyp'),'hyp'])
lemma('ei_small_signed_code',A,[inorm(A),le(imag(A),1)],smallA,
 cases(smallA,eq(ap,0),cases(smallA,eq(an,0),altProof(smallSet(A),0,both('hyp','hyp')),
 altProof(smallSet(A),2,both('hyp',nzN))),have(eq(an,0),pz,altProof(smallSet(A),1,both(nzP,'hyp')))))
const Sum=add(add(sq(imag(A)),sq(imag(B))),sq(imag(D))),T=add(sq(imag(A)),sq(imag(B)))
const twoEq=eq(2,Sum)
const sqALe=trans(sq(imag(A)),T,Sum,leAddR(sq(imag(A)),sq(imag(B))),leAddR(T,sq(imag(D))))
const sqBLe=trans(sq(imag(B)),T,Sum,leAddL(sq(imag(A)),sq(imag(B))),leAddR(T,sq(imag(D))))
const boundMag=(C,h)=>notLt(1,imag(C),intro(conflict(2,4,witness(1),
 trans(4,sq(imag(C)),2,convert(4,sq(imag(C)),mul(2,2),sq(imag(C)),times(2,imag(C),2,imag(C),'hyp','hyp')),
 trans(sq(imag(C)),Sum,2,h,fromEq(Sum,2,sym()))))))
lemma('ei_norm_one_bounds',flat(X),[enorm(X),normG(X,1)],and(le(imag(A),1),le(imag(B),1)),
 normalizeI(isub(A,B),D,unpack([inorm(D),ieq(isub(A,B),D)],'hyp',
 have(twoEq,via(mul(2,1),'ring',apply('ei_norm_double',flat(X,D,1))),both(boundMag(A,sqALe),boundMag(B,sqBLe))))))
const signs=[i0,i1,ineg(i1)],uSet=UnitSet(X),uForms=units.map(u=>eeq(X,u))
const branchEq=(i,j)=>both(rw(ap,signs[i][0],'hyp',rw(an,signs[i][1],'hyp','ring')),rw(bp,signs[j][0],'hyp',rw(bn,signs[j][1],'hyp','ring')))
const unitIndex=(i,j)=>i===1&&j===0?0:i===2&&j===0?1:i===0&&j===1?2:i===0&&j===2?3:i===1&&j===1?4:i===2&&j===2?5:-1
const bCase=(i,j)=>{
 const idx=unitIndex(i,j)
 const fA=eq(ap,signs[i][0]),gA=eq(an,signs[i][1]),fB=eq(bp,signs[j][0]),gB=eq(bn,signs[j][1])
 let pf
 if(idx>=0)pf=altProof(uForms,idx,branchEq(i,j))
 else {const S=[signs[i],signs[j]],nv=(i===0&&j===0)?0:3
  const nE=iTrans(enraw(X),enraw(S),iN(nv),normCong(X,S,branchEq(i,j)),'ring')
  const e=normFunctional(X,1,nv,'hyp',nE)
  pf=absurd(nv===0?mp(eq(0,1),ne(0,1,witness(0)),sym(e)):mp(eq(1,3),ne(1,3,witness(1)),e))
 }
 return unpack([fA,gA],'hyp',unpack([fB,gB],'hyp',pf))
}
lemma('ei_norm_one_unit_set',flat(X),[enorm(X),normG(X,1)],uSet,
 unpack([inorm(A),inorm(B)],'hyp',unpack([le(imag(A),1),le(imag(B),1)],apply('ei_norm_one_bounds',flat(X)),
 splitAlt(smallSet(A),uSet,i=>splitAlt(smallSet(B),uSet,j=>bCase(i,j),apply('ei_small_signed_code',B)),apply('ei_small_signed_code',A)))))
const [n,m]=vars('norm inverseNorm')
const invForm=and(enorm(Y),eeq(emul(X,Y),eone))
lemma('ei_unit_norm_one',flat(X,n),[enorm(X),normG(X,n),UnitG(X)],eq(n,1),
 obtainAll(flat(Y),invForm,'hyp',unpack([enorm(Y),eeq(emul(X,Y),eone)],'hyp',normTotal(Y,m,
 apply('dvd_one',[n],[witness(m,sym(normProduct(X,Y,eone,n,m,1,'hyp','hyp','hyp','ring')))])))))
const invTarget=UnitG(X)
const conjEq=eeq(econj(X),Y)
const eqConjMul=eTrans(emul(X,Y),emul(X,econj(X)),eone,eMulCong(X,X,Y,econj(X),eRefl(X),eSym(econj(X),Y)),
 eTrans(emul(X,econj(X)),escalar(enraw(X)),eone,use('ei_econj_norm',...flat(X)),both('hyp','ring')))
lemma('ei_norm_one_unit',flat(X),[normG(X,1)],invTarget,
 normalizeE(econj(X),Y,unpack([enorm(Y),conjEq],'hyp',witnesses(flat(Y),both('hyp',eqConjMul)))))
// Six units are precisely the small explicit signed Eisenstein codes; norm1 implies inverse and vice versa.
lemma('ei_unit_classification',flat(X),[enorm(X),UnitG(X)],UnitSet(X),normTotal(X,n,
 have(eq(n,1),apply('ei_unit_norm_one',flat(X,n)),apply('ei_norm_one_unit_set',flat(X),['hyp',change(t=>normG(X,t),n,1,'hyp','hyp')]))))
