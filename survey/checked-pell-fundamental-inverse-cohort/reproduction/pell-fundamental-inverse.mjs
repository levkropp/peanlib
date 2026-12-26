import {FF,norms} from './pell-fundamental.mjs'
import {PN,Pos,Neg,Nonneg,GtOne,rawPell} from './pell-general-invariants.mjs'
import {prodX,prodY} from './pell-general-product.mjs'
import {icode,ecode,flat,imag,inorm,ieq,ile,i0,i1,ineg,isq,imul,iadd,isub} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,absurd,cases,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
const D=icode(),A=ecode(),B=ecode(),[dp,dn]=D,[X,Y]=A,[U,V]=B,[xp,xn]=X,[yp,yn]=Y,[up,un]=U,[vp,vn]=V
const xx=imag(X),yy=imag(Y),uu=imag(U),vv=imag(V)
const [d,x,y,u,w,t]=vars('d x y u w t')
const natPN=(d,x,y)=>eq(sq(x),add(1,mul(d,sq(y))))
const sqLt=(a,b,h='hyp')=>ltLe(sq(a),sq(s(a)),sq(b),use('square_succ_strict',a),sqLE(s(a),b,h))
const fromSqLe=(a,b,h='hyp')=>notLt(b,a,intro(conflict(sq(b),sq(a),sqLt(b,a),h)))
const L=mul(u,y),R=mul(w,x)
const lEq=via(mul(sq(u),sq(y)),'ring',mul(add(1,mul(d,sq(w))),sq(y)),congr(t,mul(t,sq(y)),sq(u),add(1,mul(d,sq(w))),'hyp'), 'ring')
const rEq=via(mul(sq(w),sq(x)),'ring',mul(sq(w),add(1,mul(d,sq(y)))),congr(t,mul(sq(w),t),sq(x),add(1,mul(d,sq(y))),'hyp'),'ring')
const common=mul(d,mul(sq(w),sq(y)))
const sqbound=trans(sq(L),add(sq(y),common),sq(R),fromEq(sq(L),add(sq(y),common),lEq),
 trans(add(sq(y),common),add(sq(w),common),sq(R),plus(sq(y),sq(w),common,common,sqLE(y,w,'hyp'),refl(common)),fromEq(add(sq(w),common),sq(R),sym(rEq))))
lemma('pf_nat_cross',[d,x,y,u,w],[natPN(d,x,y),natPN(d,u,w),le(y,w)],le(L,R),fromSqLe(L,R,sqbound))
const vLtU=apply('pell_general_sq_strict_root',[w,u],[leLt(sq(w),mul(d,sq(w)),sq(u),
 convert(sq(w),mul(d,sq(w)),mul(1,sq(w)),mul(d,sq(w)),times(1,d,sq(w),sq(w),'hyp',refl(sq(w)))),
 fromEq(s(mul(d,sq(w))),sq(u),via(add(1,mul(d,sq(w))),'ring',sym())))])
const vLtUY=ltLe(w,u,mul(u,y),vLtU,convert(u,mul(u,y),mul(u,1),mul(u,y),times(u,u,1,y,refl(u),'hyp')))
const uxY=mul(mul(u,x),y),rhsV=add(mul(d,mul(w,sq(y))),w),rhsUY=add(mul(d,mul(w,sq(y))),mul(u,y))
const sqxEq=rw(sq(x),add(1,mul(d,sq(y))),'hyp','ring')
const crossTimes=convert(uxY,mul(w,sq(x)),mul(mul(u,y),x),mul(mul(w,x),x),times(mul(u,y),mul(w,x),x,x,'hyp',refl(x)))
const strictMid=convert(s(rhsV),rhsUY,s(add(w,mul(d,mul(w,sq(y))))),add(mul(u,y),mul(d,mul(w,sq(y)))),
 plusLt(w,mul(u,y),mul(d,mul(w,sq(y))),mul(d,mul(w,sq(y))),vLtUY,refl(mul(d,mul(w,sq(y))))))
const uxBound=leLt(uxY,rhsV,rhsUY,trans(uxY,mul(w,sq(x)),rhsV,crossTimes,fromEq(mul(w,sq(x)),rhsV,sqxEq)),strictMid)
lemma('pf_nat_inv_decrease',[d,x,y,u,w],[lt(0,d),lt(0,y),natPN(d,x,y),natPN(d,u,w),le(mul(u,y),mul(w,x))],lt(mul(u,x),add(mul(d,mul(w,y)),u)),
 cancelMulLt(mul(u,x),add(mul(d,mul(w,y)),u),y,convert(s(uxY),mul(add(mul(d,mul(w,y)),u),y),s(uxY),rhsUY,uxBound)))
const hs=[inorm(D),...norms(D,A),FF(D,A),...norms(D,B),GtOne(U),Pos(V)]
const pnA=PN(D,X,Y),pnB=PN(D,U,V)
const dPos=apply('pf_d_positive',flat(D,A))
const xPos=apply('pf_x_positive',flat(D,A))
const upos=apply('pell_general_gtone_pos',U)
const ybound=apply('pf_y_le_y',flat(D,A,B))
const nA=natPN(dp,xx,yy),nB=natPN(dp,uu,vv)
const natNorm=(P,Q)=>via(add(sq(imag(P)),mul(dn,sq(imag(Q)))),rw(dn,0,'hyp','ring'),'hyp')
const openFund=body=>unpack([GtOne(X),Pos(Y),// exact existing universal minimum formula projection via entry of pf_x_le_x unnecessary
  // reconstruct same minimum from FF AST directly
  FF(D,A)[2][2]],'hyp',body)
// Avoid unpacking full coded minimum in arithmetic body, use direct conjunction projections.
const yPos=left(FF(D,A)[2][2],right(GtOne(X)))
const prep=body=>have(pnA,apply('pell_general_norm_extract',flat(D,A)),have(pnB,apply('pell_general_norm_extract',flat(D,B)),
 have(Pos(D),dPos,have(eq(dn,0),apply('pell_general_pos_canon',D),have(nA,natNorm(X,Y),have(nB,natNorm(U,V),body))))))
const cross=apply('pf_nat_cross',[dp,xx,yy,uu,vv],['hyp','hyp',ybound])
lemma('pf_cross',flat(D,A,B),hs,le(mul(uu,yy),mul(vv,xx)),prep(cross))
const rX=prodX(D,U,V,X,ineg(Y)),rY=prodY(U,V,X,ineg(Y))
const canon=body=>have(Pos(X),xPos,have(Pos(U),upos,have(Pos(Y),yPos,
 have(eq(dn,0),apply('pell_general_pos_canon',D),have(eq(xn,0),apply('pell_general_pos_canon',X),have(eq(yn,0),apply('pell_general_pos_canon',Y),have(eq(un,0),apply('pell_general_pos_canon',U),have(eq(vn,0),apply('pell_general_pos_canon',V),body))))))))
const canonRw=rw(dn,0,'hyp',rw(xn,0,'hyp',rw(yn,0,'hyp',rw(un,0,'hyp',rw(vn,0,'hyp','ring')))))
const canonY=rw(xn,0,'hyp',rw(yn,0,'hyp',rw(un,0,'hyp',rw(vn,0,'hyp','ring'))))
const cY=apply('pf_cross',flat(D,A,B))
lemma('pf_inv_y_nonneg',flat(D,A,B),hs,Nonneg(rY),have(Pos(D),dPos,canon(convert(rY[1],rY[0],mul(uu,yy),mul(vv,xx),cY,canonY,canonY))))
const xBound=apply('pell_general_product_bound',flat(D,U,V,X,Y),['hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp'])
const xPosBody=have(pnA,apply('pell_general_norm_extract',flat(D,A)),have(pnB,apply('pell_general_norm_extract',flat(D,B)),
 convert(s(rX[1]),rX[0],s(mul(imag(D),mul(vv,yy))),mul(uu,xx),xBound,canonRw,canonRw)))
lemma('pf_inv_x_pos',flat(D,A,B),hs,Pos(rX),have(Pos(D),dPos,canon(xPosBody)))
const posD=leLt(0,dn,dp,zero(dn),'hyp')
const posY=leLt(0,yn,yp,zero(yn),'hyp')
const magY=ltLe(0,yp,yy,posY,witness(yn,'ring'))
const invDecrease=apply('pf_nat_inv_decrease',[dp,xx,yy,uu,vv],[posD,magY,'hyp','hyp',cY])
const less=lt(add(rX[0],U[1]),add(rX[1],U[0]))
lemma('pf_inv_x_lt_x',flat(D,A,B),hs,less,prep(canon(convert(s(less[1]),less[2],s(mul(uu,xx)),add(mul(dp,mul(vv,yy)),uu),invDecrease,canonRw,canonRw))))
export const inverseNames=['pf_cross','pf_inv_y_nonneg','pf_inv_x_pos','pf_inv_x_lt_x']
lemma('scope_pell_inverse',[],[],conj(...inverseNames.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...inverseNames.map(k=>use(k))))
