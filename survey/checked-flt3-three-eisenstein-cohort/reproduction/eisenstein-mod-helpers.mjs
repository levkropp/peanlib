import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {IRes,DivE,lRes,rCong,rAdd,rMul,rNat,rScaleZero,rNegZero,rChange} from './eisenstein-lambda-helpers.mjs'
import {vars,v,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {modEq as M} from '../tools/graphs.mjs'
import {msym,mtrans,changeM,unpackMod} from '../tools/modular.mjs'
import {iff} from '../tools/divisibility.mjs'
export const IMod=(m,A,B)=>M(m,add(A[0],B[1]),add(A[1],B[0]))
export const EMod=(m,X,Y)=>and(IMod(m,X[0],Y[0]),IMod(m,X[1],Y[1]))
const [m,r]=vars('m r'),A=icode(),B=icode(),C=icode(),D=icode(),[ap,an]=A,[bp,bn]=B,[cp,cn]=C,[dp,dn]=D
const L=add(ap,bn),K=add(an,bp),RL=add(cp,dn),RK=add(cn,dp)
const mAdd=(a,b,c,d,h='hyp',k='hyp')=>apply('nat_mod_eq_add',[m,a,b,c,d],[h,k])
const mMulRight=(a,b,c,h='hyp')=>apply('nat_mod_eq_mul_right',[m,a,b,c],[h])
const mSym=(a,b,h='hyp')=>msym(m,a,b,h)
const mTran=(a,b,c,h='hyp',k='hyp')=>mtrans(m,a,b,c,h,k)
const mCancel=(a,b,k,h='hyp')=>apply('nat_mod_eq_add_left_cancel_prime',[m,a,b,k],[h])
lemma('ei_imod_reflexive',flat(m,A),[],IMod(m,A,A),changeM(m,add(ap,an),add(an,ap),add(ap,an),add(ap,an),use('nat_mod_eq_refl',m,add(ap,an))))
lemma('ei_imod_from_eq',flat(m,A,B),[ieq(A,B)],IMod(m,A,B),changeM(m,L,K,L,L,use('nat_mod_eq_refl',m,L),'ring','hyp'))
lemma('ei_imod_res',flat(m,A,r),[],iff(IMod(m,A,iN(r)),IRes(m,A,r)),both(intro(changeM(m,ap,add(an,r),add(ap,0),add(an,r))),intro(changeM(m,add(ap,0),add(an,r),ap,add(an,r)))))
lemma('ei_imod_sym',flat(m,A,B),[IMod(m,A,B)],IMod(m,B,A),changeM(m,add(bp,an),add(bn,ap),K,L,mSym(L,K)))
const l=add(add(an,bp),cn),x=add(add(ap,bn),cn),y=add(add(an,bn),cp),common=bn
const p1=apply('nat_mod_eq_add_right',[m,L,K,cn])
const p2=apply('nat_mod_eq_add_left',[m,add(bp,cn),add(bn,cp),an])
lemma('ei_imod_trans',flat(m,A,B,C),[IMod(m,A,B),IMod(m,B,C)],IMod(m,A,C),mCancel(add(ap,cn),add(an,cp),common,changeM(m,add(common,add(ap,cn)),add(common,add(an,cp)),x,y,mTran(x,l,y,p1,changeM(m,l,y,add(an,add(bp,cn)),add(an,add(bn,cp)),p2)))))
lemma('ei_imod_add',flat(m,A,B,C,D),[IMod(m,A,B),IMod(m,C,D)],IMod(m,iadd(A,C),iadd(B,D)),changeM(m,add(add(ap,cp),add(bn,dn)),add(add(an,cn),add(bp,dp)),add(L,RL),add(K,RK),mAdd(L,K,RL,RK)))
lemma('ei_imod_neg',flat(m,A,B),[IMod(m,A,B)],IMod(m,ineg(A),ineg(B)),mSym(L,K))
const p=imul(A,C),q=imul(B,C)
lemma('ei_imod_mul_left',flat(m,A,B,C),[IMod(m,A,B)],IMod(m,p,q),changeM(m,add(p[0],q[1]),add(p[1],q[0]),add(mul(L,cp),mul(K,cn)),add(mul(K,cp),mul(L,cn)),mAdd(mul(L,cp),mul(K,cp),mul(K,cn),mul(L,cn),mMulRight(L,K,cp),mMulRight(K,L,cn,mSym(L,K)))))
const reflM=(A)=>use('ei_imod_reflexive',...flat(m,A))
const eqM=(A,B)=>apply('ei_imod_from_eq',flat(m,A,B),['ring'])
const symM=(A,B,h='hyp')=>apply('ei_imod_sym',flat(m,A,B),[h])
const transM=(A,B,C,h='hyp',k='hyp')=>apply('ei_imod_trans',flat(m,A,B,C),[h,k])
const addM=(A,B,C,D,h='hyp',k='hyp')=>apply('ei_imod_add',flat(m,A,B,C,D),[h,k])
const negM=(A,B,h='hyp')=>apply('ei_imod_neg',flat(m,A,B),[h])
const subM=(A,B,C,D,h='hyp',k='hyp')=>addM(A,B,ineg(C),ineg(D),h,negM(C,D,k))
const mulL=(A,B,C,h='hyp')=>apply('ei_imod_mul_left',flat(m,A,B,C),[h])
lemma('ei_imod_mul',flat(m,A,B,C,D),[IMod(m,A,B),IMod(m,C,D)],IMod(m,imul(A,C),imul(B,D)),
 transM(imul(A,C),imul(B,C),imul(B,D),mulL(A,B,C),transM(imul(B,C),imul(C,B),imul(B,D),eqM(imul(B,C),imul(C,B)),transM(imul(C,B),imul(D,B),imul(B,D),mulL(C,D,B),eqM(imul(D,B),imul(B,D))))))
const mulM=(A,B,C,D,h='hyp',k='hyp')=>apply('ei_imod_mul',flat(m,A,B,C,D),[h,k])
const X=[A,B],Y=[C,D],Z=ecode(),W=ecode(),[e,f]=Z,[g,h]=W
lemma('ei_emod_sym',flat(m,X,Y),[EMod(m,X,Y)],EMod(m,Y,X),unpack([IMod(m,A,C),IMod(m,B,D)],'hyp',both(symM(A,C),symM(B,D))))
lemma('ei_emod_trans',flat(m,X,Y,Z),[EMod(m,X,Y),EMod(m,Y,Z)],EMod(m,X,Z),unpack([IMod(m,A,C),IMod(m,B,D)],'hyp',unpack([IMod(m,C,e),IMod(m,D,f)],'hyp',both(transM(A,C,e),transM(B,D,f)))))
lemma('ei_emod_add',flat(m,X,Y,Z,W),[EMod(m,X,Y),EMod(m,Z,W)],EMod(m,eadd(X,Z),eadd(Y,W)),unpack([IMod(m,A,C),IMod(m,B,D)],'hyp',unpack([IMod(m,e,g),IMod(m,f,h)],'hyp',both(addM(A,C,e,g),addM(B,D,f,h)))))
lemma('ei_emod_mul',flat(m,X,Y,Z,W),[EMod(m,X,Y),EMod(m,Z,W)],EMod(m,emul(X,Z),emul(Y,W)),unpack([IMod(m,A,C),IMod(m,B,D)],'hyp',unpack([IMod(m,e,g),IMod(m,f,h)],'hyp',both(
 subM(imul(A,e),imul(C,g),imul(B,f),imul(D,h),mulM(A,C,e,g),mulM(B,D,f,h)),
 subM(iadd(imul(A,f),imul(B,e)),iadd(imul(C,h),imul(D,g)),imul(B,f),imul(D,h),addM(imul(A,f),imul(C,h),imul(B,e),imul(D,g),mulM(A,C,f,h),mulM(B,D,e,g)),mulM(B,D,f,h))))))
export const iModRes=(m,A,r,h='hyp')=>mp(IMod(m,A,iN(r)),left(imp(IRes(m,A,r),IMod(m,A,iN(r))),use('ei_imod_res',...flat(m,A,r))),h)
export const resIMod=(m,A,r,h='hyp')=>mp(IRes(m,A,r),right(imp(IMod(m,A,iN(r)),IRes(m,A,r)),use('ei_imod_res',...flat(m,A,r))),h)
export const iModTrans=(m,A,B,C,h='hyp',k='hyp')=>apply('ei_imod_trans',flat(m,A,B,C),[h,k])
export const eModTrans=(m,A,B,C,h='hyp',k='hyp')=>apply('ei_emod_trans',flat(m,A,B,C),[h,k])
export const eModMul=(m,A,B,C,D,h='hyp',k='hyp')=>apply('ei_emod_mul',flat(m,A,B,C,D),[h,k])
export const eModAdd=(m,A,B,C,D,h='hyp',k='hyp')=>apply('ei_emod_add',flat(m,A,B,C,D),[h,k])
export const eCube=X=>emul(emul(X,X),X)
lemma('ei_emod_cube',flat(m,X,Y),[EMod(m,X,Y)],EMod(m,eCube(X),eCube(Y)),eModMul(m,emul(X,X),emul(Y,Y),X,Y,eModMul(m,X,Y,X,Y)))
