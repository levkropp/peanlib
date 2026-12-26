import {PN,Pos,Neg,Nonneg,GtOne,rawPell} from './pell-general-invariants.mjs'
import './pell-general-product.mjs'
import {icode,ecode,flat,imag,inorm,ieq,ile,i0,i1,ineg,isq,imul,iadd,isub} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,absurd,cases,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
const D=icode(),A=ecode(),B=ecode(),C=ecode(),[dp,dn]=D
const [X,Y]=A,[U,V]=B,xx=imag(X),yy=imag(Y),uu=imag(U),vv=imag(V)
const [d,x,y,u,w,t,k]=vars('d x y u w tmp k')
const norms=(D,A)=>[inorm(A[0]),inorm(A[1]),rawPell(D,A[0],A[1])]
const minF=(D,A)=>{const C=ecode();return every(flat(C),impl(...norms(D,C),GtOne(C[0]),le(imag(A[0]),imag(C[0]))))}
const FF=(D,A)=>conj(GtOne(A[0]),Pos(A[1]),minF(D,A))
const hs=[inorm(D),...norms(D,A),FF(D,A)]
const xbound=(D,A,B)=>invoke(flat(C),[...norms(D,C),GtOne(C[0])],le(imag(A[0]),imag(C[0])),flat(B),['hyp','hyp','hyp','hyp'],right(Pos(A[1]),right(GtOne(A[0]))))
const openF=(D,A,p)=>unpack([GtOne(A[0]),Pos(A[1]),minF(D,A)],'hyp',p)
const normAt=(D,A)=>apply('pell_general_norm_extract',flat(D,A))
const xPositive=apply('pell_general_gtone_pos',X)
lemma('pf_x_positive',flat(D,A),hs,Pos(X),openF(D,A,xPositive))
const dPositive=apply('pell_general_d_positive_gtone',flat(D,A))
lemma('pf_d_positive',flat(D,A),hs,Pos(D),openF(D,A,have(PN(D,X,Y),normAt(D,A),dPositive)))
lemma('pf_d_nonsquare',flat(D,A,k),hs,neg(eq(dp,sq(k))),openF(D,A,have(PN(D,X,Y),normAt(D,A),apply('pell_general_d_nonsquare_gtone',flat(D,A,k)))))
lemma('pf_x_le_x',flat(D,A,B),[...hs,...norms(D,B),GtOne(U)],le(xx,uu),openF(D,A,invoke(flat(C),[...norms(D,C),GtOne(C[0])],le(xx,imag(C[0])),flat(B))))
// Strict square is valid even when the lower root is zero.
const sqLt=(a,b,h='hyp')=>ltLe(sq(a),sq(s(a)),sq(b),use('square_succ_strict',a),sqLE(s(a),b,h))
const natPN=(d,x,y)=>eq(sq(x),add(1,mul(d,sq(y))))
const natY=d=>le(y,w)
const nx=natPN(d,x,y),nu=natPN(d,u,w)
const dscale=convert(s(mul(d,sq(w))),mul(d,sq(y)),s(mul(sq(w),d)),mul(sq(y),d),
 timesLt(sq(w),sq(y),d,d,sqLt(w,y),'hyp',refl(d)))
const shifted=convert(s(add(1,mul(d,sq(w)))),add(1,mul(d,sq(y))),s(add(mul(d,sq(w)),1)),add(mul(d,sq(y)),1),
 plusLt(mul(d,sq(w)),mul(d,sq(y)),1,1,dscale,refl(1)))
const reverse=convert(s(sq(u)),sq(x),s(add(1,mul(d,sq(w)))),add(1,mul(d,sq(y))),shifted,rw(sq(u),add(1,mul(d,sq(w))),'hyp','ring'),sym())
lemma('pf_nat_y_le',[d,x,y,u,w],[lt(0,d),nx,nu,le(x,u)],le(y,w),
 notLt(w,y,intro(have(lt(sq(u),sq(x)),reverse,conflict(sq(u),sq(x),'hyp',sqLE(x,u,'hyp'))))))
const dpos=have(PN(D,X,Y),normAt(D,A),dPositive)
const naturalNorm=(D,P,Q)=>via(add(sq(imag(P)),mul(dn,sq(imag(Q)))),rw(dn,0,'hyp','ring'),'hyp')
const yBound=have(PN(D,X,Y),normAt(D,A),have(PN(D,U,V),normAt(D,B),have(Pos(D),dPositive,
 have(eq(dn,0),apply('pell_general_pos_canon',D),have(lt(0,dp),leLt(0,dn,dp,zero(dn),'hyp'),
 have(natPN(dp,xx,yy),naturalNorm(D,X,Y),have(natPN(dp,uu,vv),naturalNorm(D,U,V),
 apply('pf_nat_y_le',[dp,xx,yy,uu,vv],['hyp','hyp','hyp',apply('pf_x_le_x',flat(D,A,B))]))))))))
lemma('pf_y_le_y',flat(D,A,B),[...hs,...norms(D,B),GtOne(U),Pos(V)],le(yy,vv),openF(D,A,yBound))
const xeq=eqLE(xx,uu,apply('pf_x_le_x',flat(D,A,B)),apply('pf_x_le_x',flat(D,B,A)))
const yeq=eqLE(yy,vv,apply('pf_y_le_y',flat(D,A,B)),apply('pf_y_le_y',flat(D,B,A)))
lemma('pf_unique',flat(D,A,B),[...hs,...norms(D,B),FF(D,B)],conj(eq(xx,uu),eq(yy,vv)),openF(D,A,openF(D,B,pack(xeq,yeq))))
export const fundNames=['pf_x_positive','pf_d_positive','pf_d_nonsquare','pf_x_le_x','pf_y_le_y','pf_unique']
lemma('scope_pell_fundamental',[],[],conj(...fundNames.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...fundNames.map(k=>use(k))))
