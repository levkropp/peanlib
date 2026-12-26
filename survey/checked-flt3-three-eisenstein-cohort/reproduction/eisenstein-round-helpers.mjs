import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
import {division as D} from '../tools/graphs.mjs'
const [a,n,q,r,k,t]=vars('a n q r k quotient'),A=icode(),B=icode(),C=icode(),E=icode(),Q=icode(),X=[A,B],[ap,an]=A,[bp,bn]=B
const nBound=(n,E)=>le(mul(2,imag(E)),n)
const iRound=(A,n,Q,E)=>conj(inorm(Q),inorm(E),nBound(n,E),ieq(A,iadd(imul(iN(n),Q),E)))
const natRound=(a,n,q,E)=>conj(inorm(E),nBound(n,E),ieq(iN(a),iadd(imul(iN(n),iN(q)),E)))
const nRoundG=exists(flat(t,E),natRound(a,n,t,E))
const qE=eq(add(mul(n,q),r),a)
const low=have(le(mul(2,imag(iN(r))),n),convert(mul(2,imag(iN(r))),n,mul(2,r),n,'hyp'),witnesses(flat(q,iN(r)),pack('ring','hyp',via(a,'ring',add(mul(n,q),r),sym(),'ring'))))
const kle=cancel(k,r,r,convert(add(k,r),add(r,r),n,mul(2,r),weaken(n,mul(2,r),notLe(mul(2,r),n)),via(add(r,k),'ring','hyp'),'ring'))
const bound=convert(mul(2,imag(ineg(iN(k)))),n,add(k,k),add(r,k),plus(k,r,k,k,kle,refl(k)),'ring','hyp')
const high=gap(k,r,n,witnesses(flat(s(q),ineg(iN(k))),pack('ring',bound,
 via(add(a,k),'ring',add(add(mul(n,q),r),k),rw(a,add(mul(n,q),r),sym(),'ring'),add(mul(n,q),add(r,k)),'ring',add(mul(n,q),n),rw(add(r,k),n,'hyp','ring'),'ring'))),weaken(r,n))
lemma('ei_nat_round',[a,n],[lt(0,n)],nRoundG,obtainAll([q,r],D(a,n,q,r),apply('division_total',[a,n]),unpack([lt(r,n),qE],'hyp',cases(nRoundG,le(mul(2,r),n),low,high))))
const normSplit=either(eq(ap,0),eq(an,0))
lemma('ei_signed_split',flat(A),[inorm(A)],normSplit,cases(normSplit,eq(ap,0),intro(absurd(mp(eq(ap,0),'hyp'))),
 intro(apply('signed_nonzero_negative_forces_zero_positive',[an,ap],[via(mul(ap,an),'ring','hyp'),'hyp']))))
const roundGoal=exists(flat(Q,E),iRound(A,n,Q,E))
const roundNatBranch=(val,negative)=>{
 const F=iadd(imul(iN(n),iN(t)),E),E2=negative?ineg(E):E,T2=negative?ineg(iN(t)):iN(t)
 const FE=natRound(val,n,t,E),normE=inorm(E),boundE=nBound(n,E),eqF=ieq(iN(val),F)
 const signEq=negative?rw(bp,0,'hyp','ring'):rw(bn,0,'hyp','ring')
 const Csign=negative?ineg(iN(val)):iN(val)
 const aEq=iTrans(A,B,Csign,'hyp',signEq)
 const eq2=negative?iTrans(A,Csign,ineg(F),aEq,iNegCong(iN(val),F)):iTrans(A,Csign,F,aEq,'hyp')
 const eq3=negative?iTrans(A,ineg(F),iadd(imul(iN(n),T2),E2),eq2,'ring'):eq2
 const normalE=negative?via(mul(E[0],E[1]),'ring','hyp'):'hyp'
 const bo=negative?convert(mul(2,imag(E2)),n,mul(2,imag(E)),n,'hyp'):'hyp'
 return obtainAll(flat(t,E),FE,apply('ei_nat_round',[val,n]),unpack([normE,boundE,eqF],'hyp',witnesses(flat(T2,E2),pack('ring',normalE,bo,eq3))))
}
lemma('ei_signed_round',flat(A,n),[lt(0,n)],roundGoal,
 normalizeI(A,B,unpack([inorm(B),ieq(A,B)],'hyp',cases(roundGoal,eq(bp,0),roundNatBranch(bn,true),
 have(eq(bn,0),apply('signed_nonzero_negative_forces_zero_positive',[bn,bp],[via(mul(bp,bn),'ring','hyp'),'hyp']),roundNatBranch(bp,false))))))
export const iRoundTotal=(A,n,Q,E,body)=>obtainAll(flat(Q,E),iRound(A,n,Q,E),apply('ei_signed_round',flat(A,n)),body)
// A clean norm bound: N(a,b) ≤ |a|²+|a||b|+|b|², even before normalization.
const upper=add(add(mul(imag(A),imag(A)),mul(imag(A),imag(B))),mul(imag(B),imag(B)))
const NR=enraw(X),p=NR[0],z=NR[1]
const [m]=vars('norm')
const leP=convert(p,upper,add(p,0),add(p,z),plus(p,p,0,z,refl(p),zero(z)),'ring','ring') // replaced by explicit larger polynomial below
// Upper is exactly positive raw norm polynomial (with additional 2 ap*an+2bp*bn terms and a*b positive terms), whereas p may exclude some terms.
const extra=add(add(mul(2,mul(ap,an)),mul(2,mul(bp,bn))),add(mul(ap,bp),mul(an,bn)))
const boundP=convert(p,upper,add(p,0),add(p,extra),plus(p,p,0,extra,refl(p),zero(extra)))
const boundN=trans(m,p,upper,convert(m,p,add(z,0),add(z,m),plus(z,z,0,m,refl(z),zero(m))),boundP)
// m≤p since p=z+m; use the signed norm equality explicitly.
lemma('ei_norm_upper',flat(X,m),[normG(X,m)],le(m,upper),trans(m,p,upper,
 convert(m,p,add(0,m),add(z,m),plus(0,z,m,m,zero(z),refl(m)),'ring',via(add(p,0),sym(),'ring')),boundP))
const ua=imag(A),ub=imag(B),na=mul(2,ua),nb=mul(2,ub),n2=mul(n,n),upper4=mul(4,upper),n3=mul(3,n2)
const a4=mul(na,na),b4=mul(nb,nb),ab4=mul(na,nb)
const le4=convert(upper4,n3,add(add(a4,ab4),b4),add(add(n2,n2),n2),plus(add(a4,ab4),add(n2,n2),b4,n2,plus(a4,n2,ab4,n2,times(na,n,na,n),times(na,n,nb,n)),times(nb,n,nb,n)))
lemma('ei_norm_round_bound',flat(X,m,n),[normG(X,m),nBound(n,A),nBound(n,B)],le(mul(4,m),n3),trans(mul(4,m),upper4,n3,times(4,4,m,upper,refl(4),apply('ei_norm_upper',flat(X,m))),le4))
const upperStrict=timesLt(n3,mul(4,n2),1,1,convert(n3,mul(4,n2),add(n3,0),add(n3,n2),plus(n3,n3,1,n2,refl(n3),posMul(n,n))),witness(0),refl(1))
const strict3=convert(s(n3),mul(4,n2),add(n3,1),add(n3,n2),plus(n3,n3,1,n2,refl(n3),posMul(n,n)))
lemma('ei_norm_round_strict',flat(X,m,n),[normG(X,m),nBound(n,A),nBound(n,B),lt(0,n)],lt(m,n2),
 cancelMulLt(m,n2,4,convert(s(mul(m,4)),mul(n2,4),s(mul(4,m)),mul(4,n2),leLt(mul(4,m),n3,mul(4,n2),apply('ei_norm_round_bound',flat(X,m,n)),strict3))))
