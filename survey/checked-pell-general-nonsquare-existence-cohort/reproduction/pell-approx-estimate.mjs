import './pell-nonsquare-ratio.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
import {sqrt as S} from '../tools/graphs.mjs'
const [d,N,a,x,y,r,t,T,k]=vars('d N a x y r t T k')
const L=mul(N,N),LL=mul(L,L),M=mul(d,L),Lx=mul(L,x),ay=mul(a,y),dyy=mul(d,sq(y))
const aBound=le(a,M),xBound=le(x,mul(d,y))
const nPos=lt(0,N),dPos=lt(0,d),lPos=posMul(N,N,'hyp','hyp'),llPos=posMul(L,L,lPos,lPos)
const lgt=lt(0,L),llt=lt(0,LL),oneL=lPos
const LLeLL=convert(L,LL,mul(1,L),mul(L,L),times(1,L,L,L,lPos,refl(L)))
const NLeL=convert(N,L,mul(1,N),mul(N,N),times(1,N,N,N,'hyp',refl(N)))
const ar=[lt(0,y),le(y,N),lt(r,N),lt(t,N),eq(add(Lx,r),add(ay,t))]
const sp=[le(sq(a),mul(d,LL)),lt(mul(d,LL),sq(s(a)))]
const sqLt=(a,b,h='hyp')=>ltLe(sq(a),sq(s(a)),sq(b),use('square_succ_strict',a),sqLE(s(a),b,h))
const fromSqLe=(a,b,h='hyp')=>notLt(b,a,intro(conflict(sq(b),sq(a),sqLt(b,a),h)))
const dLeDSq=convert(d,sq(d),mul(1,d),mul(d,d),times(1,d,d,d,'hyp',refl(d)))
const aSqBound=trans(sq(a),mul(d,LL),sq(M),'hyp',
 convert(mul(d,LL),sq(M),mul(d,LL),mul(sq(d),LL),times(d,sq(d),LL,LL,dLeDSq,refl(LL))))
lemma('pell_scaled_root_bound',[d,N,a],[dPos,nPos,...sp],aBound,fromSqLe(a,M,aSqBound))
const near1=leLt(Lx,add(ay,t),add(ay,N),witness(r,'hyp'),convert(s(add(ay,t)),add(ay,N),s(add(t,ay)),add(N,ay),plusLt(t,N,ay,ay,'hyp',refl(ay))))
const near2=leLt(ay,add(Lx,r),add(Lx,N),witness(t,sym()),convert(s(add(Lx,r)),add(Lx,N),s(add(r,Lx)),add(N,Lx),plusLt(r,N,Lx,Lx,'hyp',refl(Lx))))
lemma('pell_scaled_near',[N,a,x,y,r,t],[nPos,...ar],and(lt(Lx,add(ay,N)),lt(ay,add(Lx,N))),both(near1,near2))
const nearF=lt(Lx,add(ay,N)),nearR=lt(ay,add(Lx,N))
const axL=leLt(Lx,add(ay,N),mul(L,s(mul(d,y))), 'hyp',fromEq(add(ay,N),mul(L,s(mul(d,y))))) // replaced by actual inequality below
const rhsBound=convert(add(ay,N),mul(L,s(mul(d,y))),add(ay,N),add(mul(M,y),L),plus(ay,mul(M,y),N,L,times(a,M,y,y,'hyp',refl(y)),NLeL))
const xLT=cancelMulLt(x,s(mul(d,y)),L,convert(s(mul(x,L)),mul(s(mul(d,y)),L),s(Lx),mul(L,s(mul(d,y))),ltLe(Lx,add(ay,N),mul(L,s(mul(d,y))),'hyp',rhsBound)))
lemma('pell_scaled_x_bound',[d,N,a,x,y],[nPos,aBound,nearF],xBound,unsucc(x,mul(d,y),xLT))
const cross=(a,y,N)=>mul(2,mul(mul(a,y),N))
const ErrF=add(cross(M,y,N),L)
const Extra=mul(add(mul(2,M),1),sq(y))
const ErrR=add(ErrF,Extra)
const XF=mul(LL,sq(x)), YF=mul(LL,dyy)
const boundF=lt(XF,add(YF,ErrF)),boundR=lt(YF,add(XF,ErrR))
const aySqBound=convert(sq(ay),YF,mul(sq(a),sq(y)),mul(mul(d,LL),sq(y)),times(sq(a),mul(d,LL),sq(y),sq(y),'hyp',refl(sq(y))))
const crossBound=times(a,M,mul(2,mul(y,N)),mul(2,mul(y,N)),'hyp',refl(mul(2,mul(y,N))))
const crossBoundN=convert(cross(a,y,N),cross(M,y,N),mul(a,mul(2,mul(y,N))),mul(M,mul(2,mul(y,N))),crossBound)
const squareUpperF=convert(sq(add(ay,N)),add(YF,ErrF),add(sq(ay),add(cross(a,y,N),L)),add(YF,add(cross(M,y,N),L)),
 plus(sq(ay),YF,add(cross(a,y,N),L),add(cross(M,y,N),L),aySqBound,plus(cross(a,y,N),cross(M,y,N),L,L,crossBoundN,refl(L))))
const front=convert(s(XF),add(YF,ErrF),s(sq(Lx)),add(YF,ErrF),ltLe(sq(Lx),sq(add(ay,N)),add(YF,ErrF),sqLt(Lx,add(ay,N)),squareUpperF))
lemma('pell_scaled_norm_forward',[d,N,a,x,y],[aBound,sp[0],nearF],boundF,front)
const axCrossBound=convert(cross(L,x,N),cross(M,y,N),mul(x,mul(2,mul(L,N))),mul(mul(d,y),mul(2,mul(L,N))),
 times(x,mul(d,y),mul(2,mul(L,N)),mul(2,mul(L,N)),'hyp',refl(mul(2,mul(L,N)))))
const sqNearR=ltLe(sq(ay),sq(add(Lx,N)),add(XF,ErrF),sqLt(ay,add(Lx,N)),
 convert(sq(add(Lx,N)),add(XF,ErrF),add(XF,add(cross(L,x,N),L)),add(XF,add(cross(M,y,N),L)),
 plus(XF,XF,add(cross(L,x,N),L),add(cross(M,y,N),L),refl(XF),plus(cross(L,x,N),cross(M,y,N),L,L,axCrossBound,refl(L)))))
const extraBound=times(add(mul(2,a),1),add(mul(2,M),1),sq(y),sq(y),
 plus(mul(2,a),mul(2,M),1,1,times(2,2,a,M,refl(2),'hyp'),refl(1)),refl(sq(y)))
const rootStrict=convert(s(YF),mul(sq(s(a)),sq(y)),s(mul(mul(d,LL),sq(y))),mul(sq(s(a)),sq(y)),
 timesLt(mul(d,LL),sq(s(a)),sq(y),sq(y),'hyp',posMul(y,y,'hyp','hyp'),refl(sq(y))))
const upperR=convert(mul(sq(s(a)),sq(y)),add(XF,ErrR),add(sq(ay),mul(add(mul(2,a),1),sq(y))),add(add(XF,ErrF),Extra),
 plus(sq(ay),add(XF,ErrF),mul(add(mul(2,a),1),sq(y)),Extra,weaken(sq(ay),add(XF,ErrF),sqNearR),extraBound))
lemma('pell_scaled_norm_reverse',[d,N,a,x,y],[aBound,xBound,sp[1],lt(0,y),nearR],boundR,ltLe(YF,mul(sq(s(a)),sq(y)),add(XF,ErrR),rootStrict,upperR))
// Uniform bounded norm and lower denominator bound.
const C=add(mul(4,d),2),capF=mul(add(mul(2,d),1),LL)
const crossCap=convert(cross(M,y,N),mul(mul(2,d),LL),mul(y,mul(2,mul(M,N))),mul(N,mul(2,mul(M,N))),
 times(y,N,mul(2,mul(M,N)),mul(2,mul(M,N)),'hyp',refl(mul(2,mul(M,N)))))
const fCap=convert(ErrF,capF,add(cross(M,y,N),L),add(mul(mul(2,d),LL),LL),plus(cross(M,y,N),mul(mul(2,d),LL),L,LL,crossCap,LLeLL))
const eCap=convert(Extra,capF,mul(add(mul(2,M),1),sq(y)),add(mul(mul(2,d),LL),LL),
 trans(Extra,mul(add(mul(2,M),1),L),add(mul(mul(2,d),LL),LL),times(add(mul(2,M),1),add(mul(2,M),1),sq(y),L,refl(add(mul(2,M),1)),sqLE(y,N,'hyp')),
 convert(mul(add(mul(2,M),1),L),add(mul(mul(2,d),LL),LL),add(mul(mul(2,d),LL),L),add(mul(mul(2,d),LL),LL),plus(mul(mul(2,d),LL),mul(mul(2,d),LL),L,LL,refl(mul(mul(2,d),LL)),LLeLL))))
const rCap=convert(ErrR,mul(C,LL),add(ErrF,Extra),add(capF,capF),plus(ErrF,capF,Extra,capF,fCap,eCap))
const fCapC=trans(ErrF,capF,mul(C,LL),fCap,witness(capF,'ring'))
const uniformF=cancelMulLt(sq(x),add(dyy,C),LL,
 convert(s(mul(sq(x),LL)),mul(add(dyy,C),LL),s(XF),add(YF,mul(C,LL)),ltLe(XF,add(YF,ErrF),add(YF,mul(C,LL)),'hyp',plus(YF,YF,ErrF,mul(C,LL),refl(YF),fCapC))))
const uniformR=cancelMulLt(dyy,add(sq(x),C),LL,
 convert(s(mul(dyy,LL)),mul(add(sq(x),C),LL),s(YF),add(XF,mul(C,LL)),ltLe(YF,add(XF,ErrR),add(XF,mul(C,LL)),'hyp',plus(XF,XF,ErrR,mul(C,LL),refl(XF),rCap))))
lemma('pell_scaled_uniform_norm',[d,N,x,y],[nPos,le(y,N),boundF,boundR],and(lt(sq(x),add(dyy,C)),lt(dyy,add(sq(x),C))),both(uniformF,uniformR))
const aa=mul(mul(2,d),T),bb=add(1,mul(add(mul(2,d),1),sq(T))),small=lt(add(aa,bb),N)
const crossSmall=convert(cross(M,y,N),mul(L,mul(aa,N)),mul(y,mul(2,mul(M,N))),mul(T,mul(2,mul(M,N))),times(y,T,mul(2,mul(M,N)),mul(2,mul(M,N)),'hyp',refl(mul(2,mul(M,N)))))
const eCoeff=convert(add(mul(2,M),1),mul(L,add(mul(2,d),1)),add(mul(2,M),1),add(mul(2,M),L),plus(mul(2,M),mul(2,M),1,L,refl(mul(2,M)),lPos))
const extraSmall=convert(Extra,mul(L,mul(add(mul(2,d),1),sq(T))),Extra,mul(mul(L,add(mul(2,d),1)),sq(T)),times(add(mul(2,M),1),mul(L,add(mul(2,d),1)),sq(y),sq(T),eCoeff,sqLE(y,T,'hyp')))
const errSmall=convert(ErrR,mul(L,add(mul(aa,N),bb)),add(add(cross(M,y,N),L),Extra),add(add(mul(L,mul(aa,N)),L),mul(L,mul(add(mul(2,d),1),sq(T)))),
 plus(add(cross(M,y,N),L),add(mul(L,mul(aa,N)),L),Extra,mul(L,mul(add(mul(2,d),1),sq(T))),plus(cross(M,y,N),mul(L,mul(aa,N)),L,L,crossSmall,refl(L)),extraSmall))
const bMul=convert(bb,mul(bb,N),mul(bb,1),mul(bb,N),times(bb,bb,1,N,refl(bb),'hyp'))
const sumLe=convert(add(mul(aa,N),bb),mul(add(aa,bb),N),add(mul(aa,N),bb),add(mul(aa,N),mul(bb,N)),plus(mul(aa,N),mul(aa,N),bb,mul(bb,N),refl(mul(aa,N)),bMul))
const sumSmall=leLt(add(mul(aa,N),bb),mul(add(aa,bb),N),L,sumLe,timesLt(add(aa,bb),N,N,N,'hyp','hyp',refl(N)))
const mulSmall=convert(s(mul(L,add(mul(aa,N),bb))),LL,s(mul(add(mul(aa,N),bb),L)),mul(L,L),timesLt(add(mul(aa,N),bb),L,L,L,sumSmall,lPos,refl(L)))
lemma('pell_scaled_err_bound',[d,N,y,T],[nPos,le(y,T)],le(ErrR,mul(L,add(mul(aa,N),bb))),errSmall)
lemma('pell_scaled_err_strict',[d,N,T],[nPos,small],lt(mul(L,add(mul(aa,N),bb)),LL),mulSmall)
const rSmall=leLt(ErrR,mul(L,add(mul(aa,N),bb)),LL,apply('pell_scaled_err_bound',[d,N,y,T]),apply('pell_scaled_err_strict',[d,N,T]))
const fSmall=leLt(ErrF,ErrR,LL,witness(Extra,'rfl'),rSmall)
lemma('pell_scaled_small_norm_bounds',[d,N,y,T],[nPos,le(y,T),small],and(lt(ErrF,LL),lt(ErrR,LL)),both(fSmall,rSmall))
const fNo=unsucc(sq(x),dyy,cancelMulLt(sq(x),s(dyy),LL,convert(s(mul(sq(x),LL)),mul(s(dyy),LL),s(XF),add(YF,LL),ltLe(XF,add(YF,ErrF),add(YF,LL),'hyp',plus(YF,YF,ErrF,LL,refl(YF),weaken(ErrF,LL,'hyp'))))))
const rNo=unsucc(dyy,sq(x),cancelMulLt(dyy,s(sq(x)),LL,convert(s(mul(dyy,LL)),mul(s(sq(x)),LL),s(YF),add(XF,LL),ltLe(YF,add(XF,ErrR),add(XF,LL),'hyp',plus(XF,XF,ErrR,LL,refl(XF),weaken(ErrR,LL,'hyp'))))))
lemma('pell_scaled_small_ratio',[d,N,x,y,T],[nPos,le(y,T),small,boundF,boundR],eq(sq(x),dyy),
 unpack([lt(ErrF,LL),lt(ErrR,LL)],apply('pell_scaled_small_norm_bounds',[d,N,y,T]),eqLE(sq(x),dyy,fNo,rNo)))
const nonsquareP=d=>all(k,neg(eq(d,sq(k))))
const nt=s(add(aa,bb)),nn=lt(0,nt),dpos=lt(0,d)
const LAt=mul(nt,nt),LLAt=mul(LAt,LAt)
const approxF=conj(lt(0,y),le(y,nt),lt(r,nt),lt(t,nt),eq(add(mul(LAt,x),r),add(mul(a,y),t)))
const lessNorm=lt(sq(x),add(dyy,C)),moreNorm=lt(dyy,add(sq(x),C))
const hF=lt(mul(LLAt,sq(x)),add(mul(LLAt,dyy),add(cross(mul(d,LAt),y,nt),LAt)))
const hR=lt(mul(LLAt,dyy),add(mul(LLAt,sq(x)),add(add(cross(mul(d,LAt),y,nt),LAt),mul(add(mul(2,mul(d,LAt)),1),sq(y)))))
const ab=le(a,mul(d,LAt)),nearFn=lt(mul(LAt,x),add(mul(a,y),nt)),nearRn=lt(mul(a,y),add(mul(LAt,x),nt)),xb=le(x,mul(d,y))
const hn=neg(eq(sq(x),dyy))
const witnessTarget=conj(lt(T,y),le(y,nt),xb,lessNorm,moreNorm,hn)
const ynOut=notLe(y,T,intro(mp(eq(sq(x),dyy),'hyp',apply('pell_scaled_small_ratio',[d,nt,x,y,T],[posSucc(add(aa,bb)),'hyp',refl(nt),'hyp','hyp']))))
const done=witnesses([x,y],pack(ynOut,'hyp','hyp','hyp','hyp','hyp'))
const approxProof=obtain(a,S(mul(d,LLAt),a),use('sqrt_total',mul(d,LLAt)),unpack(S(mul(d,LLAt),a).slice(1),'hyp',
 obtainAll([x,y,r,t],approxF,apply('pell_dirichlet_scaled',[nt,a],[posSucc(add(aa,bb))]),unpack([lt(0,y),le(y,nt),lt(r,nt),lt(t,nt),eq(add(mul(LAt,x),r),add(mul(a,y),t))],'hyp',
 have(ab,apply('pell_scaled_root_bound',[d,nt,a],['hyp',posSucc(add(aa,bb)),'hyp','hyp']),
 unpack([nearFn,nearRn],apply('pell_scaled_near',[nt,a,x,y,r,t],[posSucc(add(aa,bb)),'hyp','hyp','hyp','hyp','hyp']),
 have(xb,apply('pell_scaled_x_bound',[d,nt,a,x,y],[posSucc(add(aa,bb)),'hyp','hyp']),
 have(hF,apply('pell_scaled_norm_forward',[d,nt,a,x,y]),
 have(hR,apply('pell_scaled_norm_reverse',[d,nt,a,x,y]),
 unpack([lessNorm,moreNorm],apply('pell_scaled_uniform_norm',[d,nt,x,y],[posSucc(add(aa,bb)),'hyp','hyp','hyp']),
 have(hn,apply('pell_nonsquare_no_ratio',[d,x,y]),done)))))))))))
lemma('pell_unbounded_bounded_norm',[d,T],[dpos,nonsquareP(d)],exists([x,y],witnessTarget),approxProof)
