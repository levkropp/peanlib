import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {vars,v,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {change,ne} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {modEq as M,division as D} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
import {iff} from '../tools/divisibility.mjs'
export const IRes=(m,A,r)=>M(m,A[0],add(A[1],r))
const A=icode(),B=icode(),C=icode(),X=[A,B],Y=ecode(),Z=ecode(),[ap,an]=A,[bp,bn]=B,[cp,cn]=C
const [m,r,s,u,w,k]=vars('m r s u w k')
const modAdd=(m,a,b,c,d,h='hyp',j='hyp')=>apply('nat_mod_eq_add',[m,a,b,c,d],[h,j])
const modMul=(m,a,b,c,d,h='hyp',j='hyp')=>apply('nat_mod_eq_mul',[m,a,b,c,d],[h,j])
const modLift=(m,a,b,k,h='hyp')=>apply('nat_mod_eq_add_right',[m,a,b,k],[h])
const modCancel=(m,a,b,k,h='hyp')=>apply('nat_mod_eq_add_left_cancel_prime',[m,a,b,k],[h])
const modSelf=(m,a)=>use('nat_mod_eq_refl',m,a)
const sum=iadd(A,B),prod=imul(A,B),fr=iN(r),fs=iN(s)
const L=add(ap,bn),K=add(an,bp),R=add(add(an,r),bn)
lemma('ei_ires_congr',flat(m,A,B,r),[ieq(A,B),IRes(m,A,r)],IRes(m,B,r),
 modCancel(m,bp,add(bn,r),an,changeM(m,add(an,bp),add(an,add(bn,r)),L,R,modLift(m,ap,add(an,r),bn),'hyp','ring')))
lemma('ei_ires_add',flat(m,A,B,r,s),[IRes(m,A,r),IRes(m,B,s)],IRes(m,sum,add(r,s)),
 changeM(m,sum[0],add(sum[1],add(r,s)),add(ap,bp),add(add(an,r),add(bn,s)),modAdd(m,ap,add(an,r),bp,add(bn,s))))
const P1=add(mul(add(an,r),add(bn,s)),mul(an,bn))
const P2=add(add(mul(an,add(bn,s)),mul(add(an,r),bn)),mul(r,s))
lemma('ei_ires_mul',flat(m,A,B,r,s),[IRes(m,A,r),IRes(m,B,s)],IRes(m,prod,mul(r,s)),
 mtrans(m,prod[0],P1,add(prod[1],mul(r,s)),
 modAdd(m,mul(ap,bp),mul(add(an,r),add(bn,s)),mul(an,bn),mul(an,bn),modMul(m,ap,add(an,r),bp,add(bn,s)),modSelf(m,mul(an,bn))),
 changeM(m,P1,add(prod[1],mul(r,s)),P2,add(prod[1],mul(r,s)),msym(m,add(prod[1],mul(r,s)),P2,modAdd(m,prod[1],add(mul(an,add(bn,s)),mul(add(an,r),bn)),mul(r,s),mul(r,s),
 modAdd(m,mul(an,bp),mul(an,add(bn,s)),mul(ap,bn),mul(add(an,r),bn),modMul(m,an,an,bp,add(bn,s),modSelf(m,an)),modMul(m,ap,add(an,r),bn,bn,'hyp',modSelf(m,bn))),modSelf(m,mul(r,s)))))))
lemma('ei_ires_zero_mul',flat(m,A),[],IRes(m,imul(iN(m),A),0),witnesses([an,ap],'ring'))
lemma('ei_ires_zero_neg',flat(m,A),[IRes(m,A,0)],IRes(m,ineg(A),0),changeM(m,an,add(ap,0),add(an,0),ap,msym(m,ap,add(an,0))))
lemma('ei_ires_res_congr',flat(m,A,r,s),[IRes(m,A,r),M(m,r,s)],IRes(m,A,s),mtrans(m,ap,add(an,r),add(an,s),'hyp',apply('nat_mod_eq_add_left',[m,r,s,an])))
lemma('ei_ires_nat',flat(m,r),[],IRes(m,iN(r),r),witnesses([0,0],'ring'))
export const rCong=(m,A,B,r,h='hyp',j='hyp')=>apply('ei_ires_congr',flat(m,A,B,r),[h,j])
export const rAdd=(m,A,B,r,s,h='hyp',j='hyp')=>apply('ei_ires_add',flat(m,A,B,r,s),[h,j])
export const rMul=(m,A,B,r,s,h='hyp',j='hyp')=>apply('ei_ires_mul',flat(m,A,B,r,s),[h,j])
export const rNat=(m,r)=>use('ei_ires_nat',m,r)
export const rScaleZero=(m,A)=>use('ei_ires_zero_mul',...flat(m,A))
export const rNegZero=(m,A,h='hyp')=>apply('ei_ires_zero_neg',flat(m,A),[h])
export const rChange=(m,A,r,s,h='hyp',j='hyp')=>apply('ei_ires_res_congr',flat(m,A,r,s),[h,j])
export const DivE=(D,X)=>{const T=ecode();return exists(flat(T),eeq(emul(D,T),X))}
export const lRes=(X,r)=>IRes(3,iadd(X[0],X[1]),r)
const lambdaProd=emul(lambda,Y),ySum=iadd(lambdaProd[0],lambdaProd[1]),Xsum=iadd(A,B),zeroScale=imul(iN(3),Y[1])
const [yp,yn]=Y[1]
lemma('ei_lambda_dvd_forward',flat(X),[DivE(lambda,X)],lRes(X,0),obtainAll(flat(Y),eeq(lambdaProd,X),'hyp',
 unpack([ieq(lambdaProd[0],A),ieq(lambdaProd[1],B)],'hyp',rCong(3,ySum,Xsum,0,iAddCong(lambdaProd[0],A,lambdaProd[1],B),rCong(3,ineg(zeroScale),ySum,0,'ring',rNegZero(3,zeroScale,rScaleZero(3,Y[1])))))))
const T=[u,w],U=ineg(iadd(A,T)),W=[U,T],candidate=emul(lambda,W)
const scale=imul(iN(3),T),bal=eq(add(Xsum[0],mul(3,u)),add(add(Xsum[1],0),mul(3,w)))
const targetEq=ieq(isub(ineg(A),scale),B)
lemma('ei_lambda_dvd_backward',flat(X),[lRes(X,0)],DivE(lambda,X),
 unpackMod(3,Xsum[0],add(Xsum[1],0),u,w,witnesses(flat(W),both('ring',
 iTrans(candidate[1],isub(ineg(A),scale),B,'ring',via(bal[2],'ring',bal[1],sym(),'ring'))))))
lemma('ei_lambda_dvd_iff',flat(X),[],iff(DivE(lambda,X),lRes(X,0)),both(use('ei_lambda_dvd_forward',...flat(X)),use('ei_lambda_dvd_backward',...flat(X))))
const lambda2=[i0,ineg(iN(3))],lambda2Prod=emul(lambda2,Y)
export const l2Res=X=>and(IRes(3,X[0],0),IRes(3,X[1],0))
lemma('ei_lambda_square',[],[],eeq(emul(lambda,lambda),lambda2),both('ring','ring'))
const vMinusU=isub(Y[1],Y[0])
lemma('ei_lambda2_forward',flat(X),[DivE(lambda2,X)],l2Res(X),obtainAll(flat(Y),eeq(lambda2Prod,X),'hyp',
 unpack([ieq(lambda2Prod[0],A),ieq(lambda2Prod[1],B)],'hyp',
 both(rCong(3,lambda2Prod[0],A,0,'hyp',rCong(3,imul(iN(3),Y[1]),lambda2Prod[0],0,'ring',rScaleZero(3,Y[1]))),
 rCong(3,lambda2Prod[1],B,0,'hyp',rCong(3,imul(iN(3),vMinusU),lambda2Prod[1],0,'ring',rScaleZero(3,vMinusU)))))))
const [u2,w2]=vars('u2 w2'),Va=[w,u],Vb=[w2,u2],Q=[isub(Va,Vb),Va],qprod=emul(lambda2,Q)
lemma('ei_lambda2_backward',flat(X),[l2Res(X)],DivE(lambda2,X),unpack([IRes(3,A,0),IRes(3,B,0)],'hyp',
 unpackMod(3,ap,add(an,0),u,w,unpackMod(3,bp,add(bn,0),u2,w2,witnesses(flat(Q),both(
 iTrans(qprod[0],imul(iN(3),Va),A,'ring',via(add(add(an,0),mul(3,w)),'ring',add(ap,mul(3,u)),sym(),'ring')),
 iTrans(qprod[1],imul(iN(3),Vb),B,'ring',via(add(add(bn,0),mul(3,w2)),'ring',add(bp,mul(3,u2)),sym(),'ring'))))))))
lemma('ei_lambda2_iff',flat(X),[],iff(DivE(lambda2,X),l2Res(X)),both(use('ei_lambda2_forward',...flat(X)),use('ei_lambda2_backward',...flat(X))))
