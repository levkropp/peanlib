import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iNormEq,eNormEq,iRefl,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
const A=icode(),B=icode(),D=icode(),[ap,an]=A,[bp,bn]=B,[dp,dn]=D,X=[A,B]
const sq=x=>mul(x,x),[n,m,k]=vars('norm otherNorm normProduct')
const sum=add(add(sq(imag(A)),sq(imag(B))),sq(imag(D))),N=enraw(X),[rp,rn]=N
lemma('ei_square_normal',A,[inorm(A)],ieq(isq(A),iN(sq(imag(A)))),
 via(add(sq(ap),sq(an)),'ring',add(add(sq(ap),sq(an)),mul(4,mul(ap,an))),rw(mul(ap,an),0,'hyp','ring'),'ring'))
export const squareNormal=A=>apply('ei_square_normal',A)
const identityL=imul(i2,N),identityR=iadd(iadd(isq(A),isq(B)),isq(isub(A,B)))
lemma('ei_norm_double_identity',flat(X),[],ieq(identityL,identityR),'ring')
const stepD=iTrans(isq(isub(A,B)),isq(D),iN(sq(imag(D))),iMulCong(isub(A,B),D,isub(A,B),D),squareNormal(D))
const aSq=iN(sq(imag(A))),bSq=iN(sq(imag(B))),dSq=iN(sq(imag(D)))
const sumSq=iadd(iadd(aSq,bSq),dSq)
const sumNorm=iAddCong(iadd(isq(A),isq(B)),iadd(aSq,bSq),isq(isub(A,B)),dSq,iAddCong(isq(A),aSq,isq(B),bSq,squareNormal(A),squareNormal(B)),stepD)
const normEq=iTrans(identityL,identityR,iN(sum),use('ei_norm_double_identity',...flat(X)),iTrans(identityR,sumSq,iN(sum),sumNorm,'ring'))
const rawDouble=eq(mul(2,rp),add(mul(2,rn),sum))
lemma('ei_norm_double_raw',flat(X,D),[inorm(A),inorm(B),inorm(D),ieq(isub(A,B),D)],rawDouble,
 via(ieq(identityL,iN(sum))[1],'ring',ieq(identityL,iN(sum))[2],normEq,'ring'))
const dProof=apply('ei_norm_double_raw',flat(X,D))
const l2=convert(mul(2,rn),mul(2,rp),add(mul(2,rn),0),add(mul(2,rn),sum),plus(mul(2,rn),mul(2,rn),0,sum,refl(mul(2,rn)),zero(sum)),'ring',sym())
const contr=conflict(mul(2,rp),mul(2,rn),convert(s(mul(2,rp)),mul(2,rn),s(mul(rp,2)),mul(rn,2),timesLt(rp,rn,2,2,'hyp',witness(1),refl(2))),l2)
const rawLe=notLt(rp,rn,intro(contr))
const nExists=ex(n,normG(X,n))
lemma('ei_norm_total',flat(X),[enorm(X)],nExists,
 unpack([inorm(A),inorm(B)],'hyp',normalizeI(isub(A,B),D,unpack([inorm(D),ieq(isub(A,B),D)],'hyp',
 have(rawDouble,dProof,gap(n,rn,rp,witness(n,via(rp,'ring',sym())),rawLe))))))
const eqRP=eq(rp,add(rn,n))
const dSum=eq(mul(2,n),sum)
const cancel2=mp(eq(add(mul(2,n),mul(2,rn)),add(sum,mul(2,rn))),use('add_right_cancel',mul(2,n),sum,mul(2,rn)),
 via(mul(2,add(rn,n)),'ring',mul(2,rp),rw(rp,add(rn,n),'hyp','ring'),add(mul(2,rn),sum),'hyp','ring'))
lemma('ei_norm_double',flat(X,D,n),[enorm(X),inorm(D),ieq(isub(A,B),D),normG(X,n)],dSum,
 unpack([inorm(A),inorm(B)],'hyp',have(rawDouble,dProof,have(eqRP,via(add(rp,0),'ring','hyp'),cancel2))))
// Natural zero sum, square and sign magnitude.
const [a,b]=vars('a b')
const zl=convert(a,0,add(a,0),add(a,b),plus(a,a,0,b,refl(a),zero(b)),'ring','hyp')
const zr=convert(b,0,add(0,b),add(a,b),plus(0,a,b,b,zero(a),refl(b)),'ring','hyp')
lemma('ei_nat_sum_zero',[a,b],[eq(add(a,b),0)],and(eq(a,0),eq(b,0)),both(eqLE(a,0,zl,zero(a)),eqLE(b,0,zr,zero(b))))
lemma('ei_nat_sq_zero',[a],[eq(sq(a),0)],eq(a,0),['dne',intro(mp(eq(0,sq(a)),ne(0,sq(a),posMul(a,a,pos(a),pos(a))),sym()))])
const all0=and(eq(imag(A),0),eq(imag(B),0))
const eqXY0=eeq(X,ezero)
const zeroRead=unpack([eq(imag(A),0),eq(imag(B),0)],'hyp',
 unpack([eq(ap,0),eq(an,0)],apply('ei_nat_sum_zero',A),unpack([eq(bp,0),eq(bn,0)],apply('ei_nat_sum_zero',B),both(rw(ap,0,'hyp',rw(an,0,'hyp','ring')),rw(bp,0,'hyp',rw(bn,0,'hyp','ring'))))))
lemma('ei_mag_zero_pair',flat(X),[all0],eqXY0,zeroRead)
const zeroOfSum=unpack([eq(add(sq(imag(A)),sq(imag(B))),0),eq(sq(imag(D)),0)],apply('ei_nat_sum_zero',[add(sq(imag(A)),sq(imag(B))),sq(imag(D))]),
 unpack([eq(sq(imag(A)),0),eq(sq(imag(B)),0)],apply('ei_nat_sum_zero',[sq(imag(A)),sq(imag(B))]),apply('ei_mag_zero_pair',flat(X),[both(apply('ei_nat_sq_zero',[imag(A)]),apply('ei_nat_sq_zero',[imag(B)]))])))
lemma('ei_norm_zero_imp',flat(X),[enorm(X),normG(X,0)],eqXY0,
 normalizeI(isub(A,B),D,unpack([inorm(D),ieq(isub(A,B),D)],'hyp',have(eq(sum,0),via(mul(2,0),sym(apply('ei_norm_double',flat(X,D,0))),'ring'),zeroOfSum))))
lemma('ei_norm_functional',flat(X,n,m),[normG(X,n),normG(X,m)],eq(n,m),
 via(ieq(iN(n),iN(m))[1], 'ring',ieq(iN(n),iN(m))[2],iTrans(iN(n),N,iN(m),iSym(N,iN(n))),'ring'))
lemma('ei_norm_zero_of_zero',flat(X),[eqXY0],normG(X,0),iTrans(N,enraw(ezero),i0,normCong(X,ezero),'ring'))
lemma('ei_norm_nonzero',flat(X,n),[enorm(X),normG(X,n),eNonzero(X)],lt(0,n),
 pos(n,intro(mp(eqXY0,'hyp',apply('ei_norm_zero_imp',flat(X),['hyp',change(t=>normG(X,t),n,0,'hyp','hyp')])))))
const Y=ecode(),Z=ecode(),rawXY=emul(X,Y),normXY=enraw(rawXY),normZ=enraw(Z),prod=mul(n,m)
const factorN=iMulCong(enraw(X),iN(n),enraw(Y),iN(m))
const multN=iTrans(normZ,normXY,iN(prod),iSym(normXY,normZ,normCong(rawXY,Z)),
 iTrans(normXY,imul(enraw(X),enraw(Y)),iN(prod),use('ei_norm_mul_raw',...flat(X,Y)),iTrans(imul(enraw(X),enraw(Y)),imul(iN(n),iN(m)),iN(prod),factorN,'ring')))
lemma('ei_norm_product',flat(X,Y,Z,n,m,k),[eeq(rawXY,Z),normG(X,n),normG(Y,m),normG(Z,k)],eq(k,prod),apply('ei_norm_functional',flat(Z,k,prod),['hyp',multN]))
export const normTotal=(X,n,body)=>obtain(n,normG(X,n),apply('ei_norm_total',flat(X)),body)
export const normProduct=(X,Y,Z,n,m,k,h='hyp',a='hyp',b='hyp',c='hyp')=>apply('ei_norm_product',flat(X,Y,Z,n,m,k),[h,a,b,c])
export const normFunctional=(X,n,m,a='hyp',b='hyp')=>apply('ei_norm_functional',flat(X,n,m),[a,b])
export const normPos=(X,n,a='hyp',b='hyp',c='hyp')=>apply('ei_norm_nonzero',flat(X,n),[a,b,c])
