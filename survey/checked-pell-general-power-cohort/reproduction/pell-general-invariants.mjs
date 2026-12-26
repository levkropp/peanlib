import './eisenstein-norm-helpers.mjs'
import {icode,flat,imag,inorm,ieq,i0,i1,iN,isq,isub,imul,iadd,iSym,iTrans,iSubCong,iMulCong} from './eisenstein-core-helpers.mjs'
import {squareNormal} from './eisenstein-norm-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,invoke,induct,absurd,cases} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,posSucc,posMul} from '../tools/order.mjs'
import {pos,addCan} from '../tools/divisibility.mjs'
import {either} from '../tools/sequence.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import '../tools/squares.mjs'
const D=icode(),X=icode(),Y=icode(),U=icode(),V=icode(),[dp,dn]=D,[xp,xn]=X,[yp,yn]=Y,[up,un]=U,[vp,vn]=V
const [a,b,c,k,t]=vars('a b c k t'),xx=imag(X),yy=imag(Y),uu=imag(U),vv=imag(V),dd=imag(D)
export const Pos=([p,n])=>lt(n,p),Nonneg=([p,n])=>le(n,p),Neg=([p,n])=>lt(p,n),GtOne=([p,n])=>lt(add(1,n),p)
export const PN=(D,X,Y)=>eq(add(sq(imag(X)),mul(D[1],sq(imag(Y)))),add(1,mul(D[0],sq(imag(Y)))))
export const rawPell=(D,X,Y)=>ieq(isub(isq(X),imul(D,isq(Y))),i1)
const raw=ieq(isub(iN(sq(xx)),imul(D,iN(sq(yy)))),i1)
const normEquiv=iTrans(isub(iN(sq(xx)),imul(D,iN(sq(yy)))),isub(isq(X),imul(D,isq(Y))),i1,
 iSubCong(iN(sq(xx)),isq(X),imul(D,iN(sq(yy))),imul(D,isq(Y)),iSym(isq(X),iN(sq(xx)),squareNormal(X)),iMulCong(D,D,iN(sq(yy)),isq(Y),'ring',iSym(isq(Y),iN(sq(yy)),squareNormal(Y)))),'hyp')
lemma('pell_general_norm_extract',flat(D,X,Y),[inorm(X),inorm(Y),rawPell(D,X,Y)],PN(D,X,Y),via(raw[1],'ring',raw[2],normEquiv,'ring'))
const natPosP=A=>leLt(0,A[1],A[0],zero(A[1]),'hyp')
const natPosN=A=>leLt(0,A[0],A[1],zero(A[0]),'hyp')
const positiveP=A=>ne(0,A[0],natPosP(A))
const positiveN=A=>ne(0,A[1],natPosN(A))
const nzRev=(a,h)=>intro(mp(eq(0,a),h,sym()))
const pNz=A=>nzRev(A[0],positiveP(A))
const nNz=A=>nzRev(A[1],positiveN(A))
const zeroN=A=>apply('signed_nonzero_negative_forces_zero_positive',[A[1],A[0]],[via(mul(A[0],A[1]),'ring','hyp'),pNz(A)])
const zeroP=A=>apply('signed_nonzero_negative_forces_zero_positive',[A[0],A[1]],['hyp',nNz(A)])
lemma('pell_general_pos_canon',X,[inorm(X),Pos(X)],eq(xn,0),zeroN(X))
lemma('pell_general_neg_canon',X,[inorm(X),Neg(X)],eq(xp,0),zeroP(X))
const posCanon=A=>apply('pell_general_pos_canon',A)
const negCanon=A=>apply('pell_general_neg_canon',A)
lemma('pell_general_nonneg_canon',D,[inorm(D),Nonneg(D)],eq(dn,0),cases(eq(dn,0),eq(dn,0),'hyp',
 have(eq(dp,0),apply('signed_nonzero_negative_forces_zero_positive',[dp,dn]),absurd(conflict(0,dn,pos(dn),fromEq(dn,0,eqLE(dn,0,change(k=>le(dn,k),dp,0,'hyp','hyp'),zero(dn))))))))
const dCanon=apply('pell_general_nonneg_canon',D)
lemma('pell_general_gtone_pos',X,[GtOne(X)],Pos(X),leLt(xn,add(1,xn),xp,witness(1,'ring')))
const gpos=A=>apply('pell_general_gtone_pos',A)
lemma('pell_general_gtone_mag',X,[inorm(X),GtOne(X)],lt(1,xx),have(Pos(X),gpos(X),have(eq(xn,0),posCanon(X),convert(s(1),xx,s(add(1,xn)),xp,'hyp',rw(xn,0,'hyp','ring'),rw(xn,0,'hyp','ring')))))
const gmag=A=>apply('pell_general_gtone_mag',A)
lemma('pell_general_pos_mag',X,[Pos(X)],lt(0,xx),ltLe(0,xp,xx,natPosP(X),witness(xn,'ring')))
const pmag=A=>apply('pell_general_pos_mag',A)
const sqOneLt=a=>convert(s(1),sq(a),s(mul(1,1)),mul(a,a),timesLt(1,a,1,a,'hyp',posSucc(0),weaken(1,a)))
lemma('pell_general_square_gtone',[a],[lt(1,a)],lt(1,sq(a)),sqOneLt(a))
const squareGt=a=>apply('pell_general_square_gtone',[a])
const posSquare=a=>posMul(a,a,pos(a),pos(a))
lemma('pell_general_square_positive',[a],[neg(eq(a,0))],lt(0,sq(a)),posSquare(a))
const sqPos=a=>apply('pell_general_square_positive',[a])
const smallOne=eqLE(a,0,unsucc(a,0,strict(a,1)),zero(a))
const smallBad=absurd(mp(eq(s(0),0),['nz',0],via(sq(a),sym(),rw(a,0,smallOne,'ring'))))
const largeBad=have(lt(1,a),notLe(a,1),absurd(conflict(1,sq(a),squareGt(a),fromEq(sq(a),1))))
lemma('pell_general_sq_one',[a],[eq(sq(a),1)],eq(a,1),cases(eq(a,1),eq(a,1),'hyp',cases(eq(a,1),le(a,1),smallBad,largeBad)))
const magH=[inorm(D),inorm(X),inorm(Y),PN(D,X,Y)]
const dnZero=eq(dn,0),dpZero=eq(dp,0)
const dneg=Neg(D)
const normNeg=eq(add(sq(xx),mul(dn,sq(yy))),1)
const negEquation=via(add(1,mul(dp,sq(yy))),'hyp',rw(dp,0,'hyp','ring'))
const bothNonzero=have(lt(0,sq(xx)),sqPos(xx),have(lt(0,sq(yy)),sqPos(yy),
 have(lt(0,dn),natPosN(D),have(lt(0,mul(dn,sq(yy))),posMul(dn,sq(yy)),
 absurd(conflict(1,2,refl(2),convert(2,1,add(1,1),add(sq(xx),mul(dn,sq(yy))),plus(1,sq(xx),1,mul(dn,sq(yy))),'ring','hyp')))))))
lemma('pell_general_negative_zero',flat(D,X,Y),[...magH,dneg],either(eq(xx,0),eq(yy,0)),
 intro(have(dpZero,negCanon(D),have(normNeg,negEquation,['dne',intro(bothNonzero)]))))
const normPos=eq(sq(xx),add(1,mul(dp,sq(yy))))
const posEquation=via(add(sq(xx),mul(dn,sq(yy))),rw(dn,0,'hyp','ring'),'hyp')
const rhsX=add(1,mul(dp,sq(yy)))
const zeroEq=via(sq(0),'ring',change(k=>eq(sq(k),rhsX),xx,0,'hyp','hyp'))
const rhsPos=convert(s(0),rhsX,s(0),s(mul(dp,sq(yy))),posSucc(mul(dp,sq(yy))))
lemma('pell_general_x_nonzero',flat(D,X,Y),[...magH,Nonneg(D)],neg(eq(xx,0)),
 intro(have(dnZero,dCanon,have(normPos,posEquation,absurd(mp(eq(0,rhsX),ne(0,rhsX,rhsPos),zeroEq))))))
const sqOneFromY=via(add(sq(xx),mul(dn,sq(yy))),rw(yy,0,'hyp','ring'),add(1,mul(dp,sq(yy))),'hyp',rw(yy,0,'hyp','ring'))
lemma('pell_general_y_nonzero_gtone',flat(D,X,Y),[...magH,GtOne(X)],neg(eq(yy,0)),
 intro(have(lt(1,xx),gmag(X),have(eq(sq(xx),1),sqOneFromY,absurd(conflict(1,sq(xx),squareGt(xx),fromEq(sq(xx),1)))))))
const dpZeroNorm=via(add(1,mul(dp,sq(yy))),'hyp',rw(dp,0,'hyp','ring'))
const dpNz=intro(have(eq(add(sq(xx),mul(dn,sq(yy))),1),dpZeroNorm,absurd(conflict(1,sq(xx),squareGt(xx),convert(sq(xx),1,sq(xx),add(sq(xx),mul(dn,sq(yy))),witness(mul(dn,sq(yy)),'rfl'),'rfl','hyp')))))
lemma('pell_general_d_positive_gtone',flat(D,X,Y),[...magH,GtOne(X)],Pos(D),
 have(lt(1,xx),gmag(X),have(neg(eq(dp,0)),dpNz,have(dnZero,apply('signed_nonzero_negative_forces_zero_positive',[dn,dp],[via(mul(dp,dn),'ring','hyp'),'hyp']),change(k=>lt(k,dp),0,dn,sym(),pos(dp))))))
const dPos=apply('pell_general_d_positive_gtone',flat(D,X,Y))
const nextGap=convert(s(s(sq(t))),sq(s(t)),s(add(0,s(sq(t)))),add(mul(2,t),s(sq(t))),plusLt(0,mul(2,t),s(sq(t)),s(sq(t)),posMul(2,t,posSucc(1),pos(t)),refl(s(sq(t)))),'ring','ring')
const gapLess=absurd(conflict(sq(t),sq(a),fromEq(s(sq(t)),sq(a),sym()),sqLE(a,t)))
const gapMore=have(lt(t,a),notLe(a,t),absurd(conflict(s(sq(t)),sq(a),ltLe(s(sq(t)),sq(s(t)),sq(a),nextGap,sqLE(s(t),a)),fromEq(sq(a),s(sq(t))))))
lemma('pell_general_no_successor_square',[a,t],[lt(1,a),eq(sq(a),s(sq(t)))], 'bot',
 cases('bot',eq(t,0),conflict(1,sq(a),squareGt(a),fromEq(sq(a),1,via(s(sq(t)),'hyp',rw(t,0,'hyp','ring')))),cases('bot',le(a,t),gapLess,gapMore)))
const nonsqEq=via(add(sq(xx),mul(dn,sq(yy))),rw(dn,0,'hyp','ring'),add(1,mul(dp,sq(yy))),'hyp',rw(dp,sq(k),'hyp','ring'))
lemma('pell_general_d_nonsquare_gtone',flat(D,X,Y,k),[...magH,GtOne(X)],neg(eq(dp,sq(k))),
 intro(have(lt(1,xx),gmag(X),have(Pos(D),dPos,have(dnZero,posCanon(D),apply('pell_general_no_successor_square',[xx,mul(k,yy)],['hyp',nonsqEq]))))))
const normEq1=via(add(sq(xx),mul(dn,sq(yy))),rw(xx,1,'hyp','ring'),add(1,mul(dp,sq(yy))),'hyp','rfl')
const dEq=mulCancel(dn,dp,sq(yy),addCan(mul(dn,sq(yy)),mul(dp,sq(yy)),1,normEq1),nzRev(sq(yy),ne(0,sq(yy),sqPos(yy))))
const dZero=cases(eq(dd,0),eq(dp,0),rw(dp,0,'hyp',rw(dn,0,via(dp,'hyp','hyp'),'ring')),
 absurd(mp(eq(dp,0),'hyp',via(dn,sym(dEq),apply('signed_nonzero_negative_forces_zero_positive',[dn,dp],[via(mul(dp,dn),'ring','hyp'),'hyp'])))))
lemma('pell_general_x_one_y_zero',flat(D,X,Y),[...magH,neg(eq(dd,0)),eq(xx,1)],eq(yy,0),
 ['dne',intro(mp(eq(dd,0),'hyp',have(eq(dn,dp),dEq,dZero)))])
lemma('pell_general_y_zero_x_one',flat(D,X,Y),[...magH,eq(yy,0)],eq(xx,1),
 apply('pell_general_sq_one',[xx],[sqOneFromY]))
