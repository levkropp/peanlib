import '../tools/proofs.mjs'
import '../tools/signed-codes.mjs'
import {vars,v,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
export const icode=()=>vars('positive negative'),ecode=()=>[icode(),icode()],flat=(...xs)=>xs.flatMap(function walk(x){return Array.isArray(x)&&typeof x[0]!=='string'?x.flatMap(walk):[x]})
export const i0=[0,0],i1=[1,0],i2=[2,0],iN=n=>[n,0],inorm=([p,n])=>eq(mul(p,n),0),imag=([p,n])=>add(p,n)
export const ieq=([p,n],[q,m])=>eq(add(p,m),add(n,q)),ile=([p,n],[q,m])=>le(add(p,m),add(n,q))
export const ineg=([p,n])=>[n,p],iadd=([p,n],[q,m])=>[add(p,q),add(n,m)],isub=(a,b)=>iadd(a,ineg(b)),imul=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))],isq=A=>imul(A,A)
export const ezero=[i0,i0],eone=[i1,i0],omega=[i0,i1],lambda=[ineg(i1),i1],escalar=A=>[A,i0]
export const enorm=([a,b])=>and(inorm(a),inorm(b)),eeq=([a,b],[c,d])=>and(ieq(a,c),ieq(b,d))
export const eadd=([a,b],[c,d])=>[iadd(a,c),iadd(b,d)],eneg=([a,b])=>[ineg(a),ineg(b)],esub=(A,B)=>eadd(A,eneg(B))
export const emul=([a,b],[c,d])=>[isub(imul(a,c),imul(b,d)),isub(iadd(imul(a,d),imul(b,c)),imul(b,d))]
export const econj=([a,b])=>[isub(a,b),ineg(b)],enraw=([a,b])=>iadd(isub(isq(a),imul(a,b)),isq(b)),normG=(A,n)=>ieq(enraw(A),iN(n))
export const eNonzero=A=>neg(eeq(A,ezero))
export const iNormEq=(A,B)=>and(inorm(B),ieq(A,B)),eNormEq=(A,B)=>and(enorm(B),eeq(A,B))
const A=icode(),B=icode(),C=icode(),D=icode(),[ap,an]=A,[bp,bn]=B,[cp,cn]=C,[dp,dn]=D
export const iRefl=A=>'ring'
export const iSym=(A,B,h='hyp')=>apply('signed_eq_symm',flat(A,B),[h])
export const iTrans=(A,B,C,h='hyp',k='hyp')=>apply('signed_eq_trans',flat(A,B,C),[h,k])
const aEq=ieq(A,B),bEq=ieq(C,D)
const aL=add(add(ap,bn),add(cp,dn)),aM=add(add(an,bp),add(cp,dn)),aR=add(add(an,bp),add(cn,dp))
lemma('ei_iadd_congr',flat(A,B,C,D),[aEq,bEq],ieq(iadd(A,C),iadd(B,D)),
 via(aL,'ring',aM,rw(add(ap,bn),add(an,bp),'hyp','ring'),aR,rw(add(cp,dn),add(cn,dp),'hyp','ring'),'ring'))
lemma('ei_ineg_congr',flat(A,B),[aEq],ieq(ineg(A),ineg(B)),via(add(an,bp),'ring',add(ap,bn),sym(),'ring'))
const mL=add(mul(add(ap,bn),cp),mul(add(an,bp),cn)),mM=add(mul(add(an,bp),cp),mul(add(an,bp),cn)),mR=add(mul(add(an,bp),cp),mul(add(ap,bn),cn))
const t=v('factor')
lemma('ei_imul_congr_left',flat(A,B,C),[aEq],ieq(imul(A,C),imul(B,C)),
 via(mL,'ring',mM,congr(t,add(mul(t,cp),mul(add(an,bp),cn)),add(ap,bn),add(an,bp),'hyp'),mR,congr(t,add(mul(add(an,bp),cp),mul(t,cn)),add(an,bp),add(ap,bn),sym()),'ring'))
const mLeft=(A,B,C,h='hyp')=>apply('ei_imul_congr_left',flat(A,B,C),[h])
export const iAddCong=(A,B,C,D,h='hyp',k='hyp')=>apply('ei_iadd_congr',flat(A,B,C,D),[h,k])
export const iNegCong=(A,B,h='hyp')=>apply('ei_ineg_congr',flat(A,B),[h])
export const iSubCong=(A,B,C,D,h='hyp',k='hyp')=>iAddCong(A,B,ineg(C),ineg(D),h,iNegCong(C,D,k))
const iMulCongProof=(A,B,C,D,h='hyp',k='hyp')=>iTrans(imul(A,C),imul(B,C),imul(B,D),mLeft(A,B,C,h),
 iTrans(imul(B,C),imul(C,B),imul(B,D),'ring',iTrans(imul(C,B),imul(D,B),imul(B,D),mLeft(C,D,B,k),'ring')))
lemma('ei_imul_congr',flat(A,B,C,D),[aEq,bEq],ieq(imul(A,C),imul(B,D)),iMulCongProof(A,B,C,D))
export const iMulCong=(A,B,C,D,h='hyp',k='hyp')=>apply('ei_imul_congr',flat(A,B,C,D),[h,k])
const imCong=iMulCong
const X=ecode(),Y=ecode(),Z=ecode(),W=ecode(),[x1,x2]=X,[y1,y2]=Y,[z1,z2]=Z,[w1,w2]=W
const XeqY=[ieq(x1,y1),ieq(x2,y2)],YeqZ=[ieq(y1,z1),ieq(y2,z2)],ZeqW=[ieq(z1,w1),ieq(z2,w2)]
export const eRefl=A=>both('ring','ring')
lemma('ei_eeq_sym',flat(X,Y),[eeq(X,Y)],eeq(Y,X),unpack(XeqY,'hyp',both(iSym(x1,y1),iSym(x2,y2))))
lemma('ei_eeq_trans',flat(X,Y,Z),[eeq(X,Y),eeq(Y,Z)],eeq(X,Z),unpack(XeqY,'hyp',unpack(YeqZ,'hyp',both(iTrans(x1,y1,z1),iTrans(x2,y2,z2)))))
export const eSym=(A,B,h='hyp')=>apply('ei_eeq_sym',flat(A,B),[h])
export const eTrans=(A,B,C,h='hyp',k='hyp')=>apply('ei_eeq_trans',flat(A,B,C),[h,k])
lemma('ei_eadd_congr',flat(X,Y,Z,W),[eeq(X,Y),eeq(Z,W)],eeq(eadd(X,Z),eadd(Y,W)),
 unpack(XeqY,'hyp',unpack(ZeqW,'hyp',both(iAddCong(x1,y1,z1,w1),iAddCong(x2,y2,z2,w2)))))
lemma('ei_eneg_congr',flat(X,Y),[eeq(X,Y)],eeq(eneg(X),eneg(Y)),unpack(XeqY,'hyp',both(iNegCong(x1,y1),iNegCong(x2,y2))))
const ac=imCong(x1,y1,z1,w1),bd=imCong(x2,y2,z2,w2),ad=imCong(x1,y1,z2,w2),bc=imCong(x2,y2,z1,w1)
const reC=iSubCong(imul(x1,z1),imul(y1,w1),imul(x2,z2),imul(y2,w2),ac,bd)
const imC=iSubCong(iadd(imul(x1,z2),imul(x2,z1)),iadd(imul(y1,w2),imul(y2,w1)),imul(x2,z2),imul(y2,w2),
 iAddCong(imul(x1,z2),imul(y1,w2),imul(x2,z1),imul(y2,w1),ad,bc),bd)
lemma('ei_emul_congr',flat(X,Y,Z,W),[eeq(X,Y),eeq(Z,W)],eeq(emul(X,Z),emul(Y,W)),unpack(XeqY,'hyp',unpack(ZeqW,'hyp',both(reC,imC))))
export const eAddCong=(A,B,C,D,h='hyp',k='hyp')=>apply('ei_eadd_congr',flat(A,B,C,D),[h,k])
export const eNegCong=(A,B,h='hyp')=>apply('ei_eneg_congr',flat(A,B),[h])
export const eSubCong=(A,B,C,D,h='hyp',k='hyp')=>eAddCong(A,B,eneg(C),eneg(D),h,eNegCong(C,D,k))
export const eMulCong=(A,B,C,D,h='hyp',k='hyp')=>apply('ei_emul_congr',flat(A,B,C,D),[h,k])
// All ring identities concern complete equality of both signed coefficients.
lemma('ei_eadd_assoc',flat(X,Y,Z),[],eeq(eadd(eadd(X,Y),Z),eadd(X,eadd(Y,Z))),both('ring','ring'))
lemma('ei_eadd_comm',flat(X,Y),[],eeq(eadd(X,Y),eadd(Y,X)),both('ring','ring'))
lemma('ei_eadd_zero',flat(X),[],eeq(eadd(X,ezero),X),both('ring','ring'))
lemma('ei_eadd_inv',flat(X),[],eeq(eadd(X,eneg(X)),ezero),both('ring','ring'))

// Small signed algebra proof lemmas, used to expand the cubic imaginary
// associativity coordinate without an unbounded polynomial checker call.
const Q=icode(),J=icode(),K=icode(),L=icode(),T=icode(),U0=icode(),V0=icode()
lemma('ei_imul_assoc',flat(A,B,C),[],ieq(imul(imul(A,B),C),imul(A,imul(B,C))),'ring')
lemma('ei_imul_sub_right',flat(A,B,C),[],ieq(imul(isub(A,B),C),isub(imul(A,C),imul(B,C))),'ring')
lemma('ei_imul_sub_left',flat(A,B,C),[],ieq(imul(A,isub(B,C)),isub(imul(A,B),imul(A,C))),'ring')
lemma('ei_imul_three_right',flat(A,B,C,D),[],ieq(imul(isub(iadd(A,B),C),D),isub(iadd(imul(A,D),imul(B,D)),imul(C,D))),'ring')
lemma('ei_imul_three_left',flat(A,B,C,D),[],ieq(imul(A,isub(iadd(B,C),D)),isub(iadd(imul(A,B),imul(A,C)),imul(A,D))),'ring')
const can=(p,q,r,t,u,v)=>isub(iadd(iadd(p,q),r),iadd(iadd(t,u),v))
const collL=(p,q,r,s,t,u,v)=>isub(iadd(isub(p,q),isub(iadd(r,s),t)),isub(iadd(u,v),q))
const collR=(p,q,r,s,t,u,v)=>isub(iadd(isub(iadd(p,q),u),isub(r,s)),isub(iadd(v,t),s))
lemma('ei_iassoc_collapse_l',flat(Q,J,K,L,T,U0,V0),[],ieq(collL(Q,J,K,L,T,U0,V0),can(Q,K,L,T,U0,V0)),'ring')
lemma('ei_iassoc_collapse_r',flat(Q,J,K,L,T,U0,V0),[],ieq(collR(Q,J,K,L,T,U0,V0),can(Q,J,K,T,U0,V0)),'ring')
const aa=x1,bb=x2,cc=y1,dd=y2,ee=z1,ff=z2
const ac0=imul(aa,cc),bd0=imul(bb,dd),ad0=imul(aa,dd),bc0=imul(bb,cc)
const p0=imul(ac0,ff),q0=imul(bd0,ff),r0=imul(ad0,ee),s0=imul(bc0,ee),t0=imul(bd0,ee),u0=imul(ad0,ff),v0=imul(bc0,ff)
const left1=imul(isub(ac0,bd0),ff),left2=imul(isub(iadd(ad0,bc0),bd0),ee),left3=imul(isub(iadd(ad0,bc0),bd0),ff)
const leftExp1=isub(p0,q0),leftExp2=isub(iadd(r0,s0),t0),leftExp3=isub(iadd(u0,v0),q0)
const leftExp=iSubCong(iadd(left1,left2),iadd(leftExp1,leftExp2),left3,leftExp3,
 iAddCong(left1,leftExp1,left2,leftExp2,use('ei_imul_sub_right',...flat(ac0,bd0,ff)),use('ei_imul_three_right',...flat(ad0,bc0,bd0,ee))),
 use('ei_imul_three_right',...flat(ad0,bc0,bd0,ff)))
const aAssoc=(a,b,c)=>iSym(imul(imul(a,b),c),imul(a,imul(b,c)),use('ei_imul_assoc',...flat(a,b,c)))
const cf=imul(cc,ff),de=imul(dd,ee),df=imul(dd,ff),ce=imul(cc,ee)
const r1=imul(aa,isub(iadd(cf,de),df)),r2=imul(bb,isub(ce,df)),r3=imul(bb,isub(iadd(cf,de),df))
const assocThree=(a,b,c,d)=>iTrans(imul(a,isub(iadd(imul(b[0],b[1]),imul(c[0],c[1])),imul(d[0],d[1]))),
 isub(iadd(imul(a,imul(...b)),imul(a,imul(...c))),imul(a,imul(...d))),
 isub(iadd(imul(imul(a,b[0]),b[1]),imul(imul(a,c[0]),c[1])),imul(imul(a,d[0]),d[1])),
 use('ei_imul_three_left',...flat(a,imul(...b),imul(...c),imul(...d))),
 iSubCong(iadd(imul(a,imul(...b)),imul(a,imul(...c))),iadd(imul(imul(a,b[0]),b[1]),imul(imul(a,c[0]),c[1])),
 imul(a,imul(...d)),imul(imul(a,d[0]),d[1]),iAddCong(imul(a,imul(...b)),imul(imul(a,b[0]),b[1]),imul(a,imul(...c)),imul(imul(a,c[0]),c[1]),aAssoc(a,...b),aAssoc(a,...c)),aAssoc(a,...d)))
const rExp1=isub(iadd(p0,r0),u0),rExp2=isub(s0,q0),rExp3=isub(iadd(v0,t0),q0)
const right2proof=iTrans(r2,isub(imul(bb,ce),imul(bb,df)),rExp2,use('ei_imul_sub_left',...flat(bb,ce,df)),iSubCong(imul(bb,ce),s0,imul(bb,df),q0,aAssoc(bb,cc,ee),aAssoc(bb,dd,ff)))
const rightExp=iSubCong(iadd(r1,r2),iadd(rExp1,rExp2),r3,rExp3,
 iAddCong(r1,rExp1,r2,rExp2,assocThree(aa,[cc,ff],[dd,ee],[dd,ff]),right2proof),
 assocThree(bb,[cc,ff],[dd,ee],[dd,ff]))
const canon=can(p0,r0,s0,t0,u0,v0),LL=collL(p0,q0,r0,s0,t0,u0,v0),RR=collR(p0,r0,s0,q0,t0,u0,v0)
const lhsIm=emul(emul(X,Y),Z)[1],rhsIm=emul(X,emul(Y,Z))[1]
const assocImag=iTrans(lhsIm,LL,rhsIm,leftExp,iTrans(LL,canon,rhsIm,use('ei_iassoc_collapse_l',...flat(p0,q0,r0,s0,t0,u0,v0)),
 iTrans(canon,RR,rhsIm,iSym(RR,canon,use('ei_iassoc_collapse_r',...flat(p0,r0,s0,q0,t0,u0,v0))),iSym(rhsIm,RR,rightExp))))
lemma('ei_emul_assoc',flat(X,Y,Z),[],eeq(emul(emul(X,Y),Z),emul(X,emul(Y,Z))),both('ring',assocImag))
lemma('ei_emul_comm',flat(X,Y),[],eeq(emul(X,Y),emul(Y,X)),both('ring','ring'))
lemma('ei_emul_one',flat(X),[],eeq(emul(X,eone),X),both('ring','ring'))
lemma('ei_emul_zero',flat(X),[],eeq(emul(X,ezero),ezero),both('ring','ring'))
lemma('ei_eleft_distrib',flat(X,Y,Z),[],eeq(emul(X,eadd(Y,Z)),eadd(emul(X,Y),emul(X,Z))),both('ring','ring'))
lemma('ei_econj_congr',flat(X,Y),[eeq(X,Y)],eeq(econj(X),econj(Y)),
 unpack(XeqY,'hyp',both(iSubCong(x1,y1,x2,y2),iNegCong(x2,y2))))
lemma('ei_econj_mul',flat(X,Y),[],eeq(econj(emul(X,Y)),emul(econj(X),econj(Y))),both('ring','ring'))
lemma('ei_econj_twice',flat(X),[],eeq(econj(econj(X)),X),both('ring','ring'))
lemma('ei_econj_norm',flat(X),[],eeq(emul(X,econj(X)),escalar(enraw(X))),both('ring','ring'))
const normSub=iSubCong(isq(x1),isq(y1),imul(x1,x2),imul(y1,y2),imCong(x1,y1,x1,y1),imCong(x1,y1,x2,y2))
lemma('ei_norm_congr',flat(X,Y),[eeq(X,Y)],ieq(enraw(X),enraw(Y)),unpack(XeqY,'hyp',
 iAddCong(isub(isq(x1),imul(x1,x2)),isub(isq(y1),imul(y1,y2)),isq(x2),isq(y2),normSub,imCong(x2,y2,x2,y2))))
export const normCong=(X,Y,h='hyp')=>apply('ei_norm_congr',flat(X,Y),[h])
export const eAssoc=(X,Y,Z)=>use('ei_emul_assoc',...flat(X,Y,Z))
export const eComm=(X,Y)=>use('ei_emul_comm',...flat(X,Y))
const xy=emul(X,Y), zw=emul(Z,W), xz=emul(X,Z),yw=emul(Y,W)
const mid1=emul(X,emul(Y,zw)),mid2=emul(X,emul(emul(Y,Z),W)),mid3=emul(X,emul(emul(Z,Y),W)),mid4=emul(X,emul(Z,yw)),end=emul(xz,yw)
const swapYZ=eMulCong(Y,Y,Z,Z,eRefl(Y),eRefl(Z))
const swapYZW=eMulCong(emul(Y,Z),emul(Z,Y),W,W,eComm(Y,Z),eRefl(W))
const assoc1=eMulCong(X,X,emul(Y,zw),emul(emul(Y,Z),W),eRefl(X),eSym(emul(emul(Y,Z),W),emul(Y,zw),eAssoc(Y,Z,W)))
const assoc2=eMulCong(X,X,emul(emul(Y,Z),W),emul(emul(Z,Y),W),eRefl(X),swapYZW)
const assoc3=eMulCong(X,X,emul(emul(Z,Y),W),emul(Z,yw),eRefl(X),eAssoc(Z,Y,W))
const inter=eTrans(emul(xy,zw),mid1,end,eAssoc(X,Y,zw),eTrans(mid1,mid2,end,assoc1,eTrans(mid2,mid3,end,assoc2,eTrans(mid3,mid4,end,assoc3,eSym(end,mid4,eAssoc(X,Z,yw))))))
lemma('ei_emul_interchange',flat(X,Y,Z,W),[],eeq(emul(xy,zw),end),inter)
lemma('ei_scalar_mul',flat(A,B),[],eeq(emul(escalar(A),escalar(B)),escalar(imul(A,B))),both('ring','ring'))
// Norm multiplication via conjugation and complete algebra, avoiding high-degree ring automation.
const XY=emul(X,Y),nx=enraw(X),ny=enraw(Y),nxy=enraw(XY),cnj=emul(econj(X),econj(Y)),nm=imul(nx,ny)
const n0=escalar(nxy),n1=emul(XY,econj(XY)),n2=emul(XY,cnj),n3=emul(emul(X,econj(X)),emul(Y,econj(Y))),n4=emul(escalar(nx),escalar(ny)),n5=escalar(nm)
const nChain=eTrans(n0,n1,n5,eSym(n1,n0,use('ei_econj_norm',...flat(XY))),eTrans(n1,n2,n5,eMulCong(XY,XY,econj(XY),cnj,eRefl(XY),use('ei_econj_mul',...flat(X,Y))),
 eTrans(n2,n3,n5,use('ei_emul_interchange',...flat(X,Y,econj(X),econj(Y))),eTrans(n3,n4,n5,eMulCong(emul(X,econj(X)),escalar(nx),emul(Y,econj(Y)),escalar(ny),use('ei_econj_norm',...flat(X)),use('ei_econj_norm',...flat(Y))),use('ei_scalar_mul',...flat(nx,ny))))))
lemma('ei_norm_mul_raw',flat(X,Y),[],ieq(nxy,nm),left(ieq(n0[1],n5[1]),nChain))
// Existence of normal integer/pair representatives from the actual PA signed normalization recipes.
const N=icode(),U=ecode()
lemma('ei_enormalize_total',flat(X),[],exists(flat(U),eNormEq(X,U)),
 obtainAll(U[0],iNormEq(x1,U[0]),apply('signed_normalize_total',x1),
 obtainAll(U[1],iNormEq(x2,U[1]),apply('signed_normalize_total',x2),
 unpack([inorm(U[0]),ieq(x1,U[0])],'hyp',unpack([inorm(U[1]),ieq(x2,U[1])],'hyp',witnesses(flat(U),both(both('hyp','hyp'),both('hyp','hyp'))))))))
export const normalizeE=(X,U,body)=>obtainAll(flat(U),eNormEq(X,U),apply('ei_enormalize_total',flat(X)),body)
export const normalizeI=(X,U,body)=>obtainAll(U,iNormEq(X,U),apply('signed_normalize_total',X),body)
