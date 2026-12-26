import {PN,Pos,Neg,Nonneg,rawPell} from './pell-general-invariants.mjs'
import {icode,flat,imag,inorm,ieq,i0,i1,iN,isq,isub,imul,iadd,iSym,iTrans,iSubCong,iMulCong} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,posSucc,posMul} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
const D=icode(),X=icode(),Y=icode(),U=icode(),V=icode(),A=icode(),B=icode(),[dp,dn]=D,[xp,xn]=X,[yp,yn]=Y,[up,un]=U,[vp,vn]=V
const [a,b,t]=vars('a b tmp'),xx=imag(X),yy=imag(Y),uu=imag(U),vv=imag(V),dd=imag(D)
const XP=mul(xx,uu),M=mul(dd,mul(yy,vv)),rhsX=add(1,mul(dp,sq(yy))),rhsU=add(1,mul(dp,sq(vv)))
const eqX=eq(sq(xx),rhsX),eqU=eq(sq(uu),rhsU)
const N=add(mul(dp,sq(yy)),mul(dp,sq(vv))),big=eq(sq(XP),add(sq(M),add(1,N)))
const magH=[inorm(D),inorm(X),inorm(Y),inorm(U),inorm(V),PN(D,X,Y),PN(D,U,V),Pos(X),Pos(U)]
const magPos=A=>apply('pell_general_pos_mag',A)
const magnitudeNZ=A=>intro(mp(eq(0,imag(A)),ne(0,imag(A),magPos(A)),sym()))
const posCanon=A=>apply('pell_general_pos_canon',A)
const negCanon=A=>apply('pell_general_neg_canon',A)
const nx=via(add(sq(xx),mul(dn,sq(yy))),rw(dn,0,'hyp','ring'),'hyp')
const nu=via(add(sq(uu),mul(dn,sq(vv))),rw(dn,0,'hyp','ring'),'hyp')
const productEq=via(mul(sq(xx),sq(uu)),'ring',mul(rhsX,sq(uu)),congr(t,mul(t,sq(uu)),sq(xx),rhsX,'hyp'),
 mul(rhsX,rhsU),congr(t,mul(rhsX,t),sq(uu),rhsU,'hyp'),rw(dn,0,'hyp','ring'))
const sqLarge=have(eqX,nx,have(eqU,nu,have(big,productEq,witness(N,via(add(sq(M),add(1,N)),'ring',sym())))))
lemma('pell_general_sq_strict_root',[a,b],[lt(sq(a),sq(b))],lt(a,b),
 notLe(b,a,intro(conflict(sq(a),sq(b),'hyp',sqLE(b,a,'hyp')))))
const casePos=have(lt(sq(M),sq(XP)),sqLarge,apply('pell_general_sq_strict_root',[M,XP]))
const caseNeg=have(eq(dp,0),apply('signed_nonzero_negative_forces_zero_positive',D),have(Neg(D),change(t=>lt(t,dn),0,dp,sym(),pos(dn)),
 have(eq(yy,0),mp(neg(eq(xx,0)),apply('pell_general_negative_zero',flat(D,X,Y)),magnitudeNZ(X)),
 have(eq(vv,0),mp(neg(eq(uu,0)),apply('pell_general_negative_zero',flat(D,U,V)),magnitudeNZ(U)),
 convert(s(M),XP,s(0),XP,posMul(xx,uu,magPos(X),magPos(U)),rw(yy,0,'hyp','ring'),'rfl')))))
lemma('pell_general_product_bound',flat(D,X,Y,U,V),magH,lt(M,XP),cases(lt(M,XP),eq(dn,0),casePos,caseNeg))
const C=imul(D,imul(Y,V))
export const prodX=(D,X,Y,U,V)=>iadd(imul(X,U),imul(D,imul(Y,V)))
export const prodY=(X,Y,U,V)=>iadd(imul(X,V),imul(Y,U))
const pX=prodX(D,X,Y,U,V),pY=prodY(X,Y,U,V)
const negLe=witness(C[0],rw(xn,0,'hyp',rw(un,0,'hyp','ring')))
const posLe=witness(C[0],rw(xn,0,'hyp',rw(un,0,'hyp','ring')))
lemma('pell_general_x_mul_positive',flat(D,X,Y,U,V),magH,Pos(pX),
 have(eq(xn,0),posCanon(X),have(eq(un,0),posCanon(U),ltLe(pX[1],XP,pX[0],leLt(pX[1],M,XP,negLe,apply('pell_general_product_bound',flat(D,X,Y,U,V))),posLe))))
const magPos4=[inorm(X),inorm(Y),inorm(U),inorm(V),Pos(X),Pos(Y),Pos(U),Pos(V)]
const atomPos=A=>leLt(0,A[1],A[0],zero(A[1]),'hyp')
const sum=add(mul(xp,vp),mul(yp,up))
const positiveSum=ltLe(0,mul(xp,vp),sum,posMul(xp,vp,atomPos(X),atomPos(V)),witness(mul(yp,up),'rfl'))
const canonRewrite=rw(xn,0,'hyp',rw(yn,0,'hyp',rw(un,0,'hyp',rw(vn,0,'hyp','ring'))))
lemma('pell_general_y_mul_positive',flat(X,Y,U,V),magPos4,Pos(pY),
 have(eq(xn,0),posCanon(X),have(eq(yn,0),posCanon(Y),have(eq(un,0),posCanon(U),have(eq(vn,0),posCanon(V),
 convert(s(pY[1]),pY[0],s(0),sum,positiveSum,canonRewrite,canonRewrite))))))
const pNorm=isub(isq(pX),imul(D,isq(pY)))
const normX=isub(isq(X),imul(D,isq(Y))),normU=isub(isq(U),imul(D,isq(V)))
const normExpr=(D,X,Y)=>isub(isq(X),imul(D,isq(Y)))
const normGoal=(D,X,Y,U,V)=>ieq(normExpr(D,prodX(D,X,Y,U,V),prodY(X,Y,U,V)),imul(normExpr(D,X,Y),normExpr(D,U,V)))
function splitNorm(coords,i=0){
 if(i===coords.length)return 'ring'
 const [p,n]=coords[i],g=normGoal(...coords),yes=[...coords],no=[...coords]
 yes[i]=[0,n];no[i]=[p,0]
 return cases(g,eq(p,0),rw(p,0,'hyp',splitNorm(yes,i+1)),
  have(eq(n,0),apply('signed_nonzero_negative_forces_zero_positive',[n,p],[via(mul(p,n),'ring','hyp'),'hyp']),rw(n,0,'hyp',splitNorm(no,i+1))))
}
const normals=[inorm(D),inorm(X),inorm(Y),inorm(U),inorm(V)]
lemma('pell_general_norm_mul_ring',flat(D,X,Y,U,V),normals,normGoal(D,X,Y,U,V),splitNorm([D,X,Y,U,V]))
lemma('pell_general_mul_norm',flat(D,X,Y,U,V),[...normals,rawPell(D,X,Y),rawPell(D,U,V)],rawPell(D,pX,pY),
 iTrans(pNorm,imul(normX,normU),i1,apply('pell_general_norm_mul_ring',flat(D,X,Y,U,V)),
 iTrans(imul(normX,normU),imul(i1,i1),i1,iMulCong(normX,i1,normU,i1),'ring')))
