import './pell-approx-collision.mjs'
import {Knorm} from './pell-approx-label.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
import {modEq as M,division as D} from '../tools/graphs.mjs'
import {i0,i1,iN,inorm,ieq,imag,imul,isq,isub,iTrans,iSym,iMulCong,iSubCong,iNormEq,normalizeI,flat} from './eisenstein-core-helpers.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {msym,mtrans,sameMod,changeM} from '../tools/modular.mjs'
import {pos} from '../tools/divisibility.mjs'
const [d,x,y,X,Y,p,n,r,t,q,w,Q,W,a,b,c,e,u,vv,h,k,l,j,z,T]=vars('d x y X Y kp kn rx ry qx qy Qx Qy a b c e u v h k l j z bound')
const K=[p,n],m=imag(K),norm=(a,b)=>isub(isq(a),imul(iN(d),isq(b)))
const NX=[sq(x),mul(d,sq(y))],NY=[sq(X),mul(d,sq(Y))]
const RawX=[mul(x,X),mul(d,mul(y,Y))],RawY=[mul(x,Y),mul(X,y)]
const A=[a,b],B=[c,e]
const P0=intro(mp(eq(p,0),'hyp','hyp'))
const nZero=['dne',intro(mp(eq(mul(p,n),0),apply('product_nonzero',[p,n],[P0,'hyp']),'hyp'))]
lemma('pell_norm_zero_component',[p,n],[inorm(K),neg(eq(p,0))],eq(n,0),nZero)
const zn=apply('pell_norm_zero_component',[p,n])
const codeM=(p,n)=>M(add(p,n),p,n)
const mod0=witnesses([1,0],rw(p,0,'hyp','ring'))
const mod1=witnesses([0,1],rw(n,0,zn,'ring'))
lemma('pell_norm_components_mod',[p,n],[inorm(K)],codeM(p,n),cases(codeM(p,n),eq(p,0),mod0,mod1))
const balanced=eq(add(add(sq(x),n),mul(m,0)),add(add(mul(d,sq(y)),p),mul(m,0)))
const cm=apply('pell_norm_components_mod',[p,n])
const mNorm=apply('nat_mod_eq_add_left_cancel',[m,n,p,sq(x),mul(d,sq(y))],[msym(m,p,n,cm),
 sameMod(m,add(n,sq(x)),add(p,mul(d,sq(y))),via(add(sq(x),n),'ring',add(mul(d,sq(y)),p),'hyp','ring'))])
lemma('pell_norm_mod',[d,x,y,p,n],[inorm(K),ieq(NX,K)],M(m,sq(x),mul(d,sq(y))),mNorm)
const residueMod=witnesses([Q,q],rw(x,add(mul(m,q),r),sym(),rw(X,add(mul(m,Q),r),sym(),'ring')))
lemma('pell_equal_residue_mod',[p,n,x,X,r,q,Q],[D(x,m,q,r),D(X,m,Q,r)],M(m,x,X),
 unpack(D(x,m,q,r).slice(1),'hyp',unpack(D(X,m,Q,r).slice(1),'hyp',residueMod)))
const xM=M(m,x,X),yM=M(m,y,Y)
const xx=apply('nat_mod_eq_mul',[m,x,x,X,x],[use('nat_mod_eq_refl',m,x),msym(m,x,X)])
const yy=apply('nat_mod_eq_mul',[m,y,y,Y,y],[use('nat_mod_eq_refl',m,y),msym(m,y,Y)])
const dyy=apply('nat_mod_eq_mul_left',[m,mul(y,Y),sq(y),d],[yy])
const RawXM=mtrans(m,RawX[0],sq(x),RawX[1],xx,mtrans(m,sq(x),mul(d,sq(y)),RawX[1],apply('pell_norm_mod',[d,x,y,p,n]),msym(m,RawX[1],mul(d,sq(y)),dyy)))
const RawYM=mtrans(m,RawY[0],mul(x,y),RawY[1],
 apply('nat_mod_eq_mul',[m,x,x,Y,y],[use('nat_mod_eq_refl',m,x),msym(m,y,Y)]),
 apply('nat_mod_eq_mul',[m,x,X,y,y],['hyp',use('nat_mod_eq_refl',m,y)]))
lemma('pell_ratio_cross_mod',[d,x,y,X,Y,p,n],[inorm(K),ieq(NX,K),xM,yM],and(M(m,...RawX),M(m,...RawY)),both(RawXM,RawYM))
const rawNorm=norm(RawX,RawY),prod=imul(NX,NY),Ksq=isq(K),magSq=iN(sq(m))
const rawEq=iTrans(rawNorm,prod,Ksq,'ring',iMulCong(NX,K,NY,K))
const magSquare=(p,n)=>via(add(sq(p),sq(n)),'ring',add(add(sq(p),sq(n)),mul(4,mul(p,n))),rw(mul(p,n),0,'hyp','ring'),'ring')
const KsqEq=magSquare(p,n)
lemma('pell_ratio_raw_norm',[d,x,y,X,Y,p,n],[inorm(K),ieq(NX,K),ieq(NY,K)],ieq(rawNorm,magSq),
 iTrans(rawNorm,Ksq,magSq,rawEq,KsqEq))
const squareEq=magSquare(a,b)
lemma('pell_norm_code_square_magnitude',[a,b],[inorm(A)],ieq(isq(A),iN(sq(imag(A)))),squareEq)
const qGoal=(u,v)=>and(inorm([u,v]),ieq([a,b],imul(iN(m),[u,v])))
const eqDiv=ieq([a,b],imul(iN(m),[h,k]))
const witnessConvert=via(add(a,mul(m,k)),'ring',add(b,mul(m,h)),'hyp','ring')
lemma('pell_signed_quotient',[p,n,a,b],[M(m,a,b)],exists([u,vv],qGoal(u,vv)),
 obtainAll([k,h],eq(add(a,mul(m,k)),add(b,mul(m,h))),'hyp',
 normalizeI([h,k],[u,vv],unpack([inorm([u,vv]),ieq([h,k],[u,vv])],'hyp',
 witnesses([u,vv],both('hyp',iTrans([a,b],imul(iN(m),[h,k]),imul(iN(m),[u,vv]),witnessConvert,iMulCong(iN(m),iN(m),[h,k],[u,vv],'ring','hyp'))))))))
const normA=norm(A,B),scaledX=imul(iN(m),A),scaledY=imul(iN(m),B)
const scaledNorm=norm(scaledX,scaledY)
const scaleEq=ieq(scaledNorm,imul(iN(sq(m)),normA))
const congrNorm=iSubCong(isq(RawX),isq(scaledX),imul(iN(d),isq(RawY)),imul(iN(d),isq(scaledY)),
 iMulCong(RawX,scaledX,RawX,scaledX),iMulCong(iN(d),iN(d),isq(RawY),isq(scaledY),'ring',iMulCong(RawY,scaledY,RawY,scaledY)))
const scaleFinal=iTrans(imul(iN(sq(m)),normA),scaledNorm,rawNorm,'ring',iSym(rawNorm,scaledNorm,congrNorm))
const scaledTarget=ieq(imul(iN(sq(m)),normA),magSq)
const mNz=ne(0,m,'hyp')
const sqMpos=posMul(m,m,'hyp','hyp')
const mqEq=via(mul(add(normA[0],0),sq(m)),'ring',mul(add(normA[1],1),sq(m)),'hyp','ring')
const cancelScale=mulCancel(add(normA[0],0),add(normA[1],1),sq(m),via(scaledTarget[1],'ring',scaledTarget[2],'hyp','ring'),intro(mp(eq(0,sq(m)),ne(0,sq(m),sqMpos),sym())))
lemma('pell_ratio_norm_divided',[d,x,y,X,Y,p,n,a,b,c,e],[lt(0,m),ieq(rawNorm,magSq),ieq(RawX,scaledX),ieq(RawY,scaledY)],ieq(normA,i1),
 have(scaledTarget,iTrans(imul(iN(sq(m)),normA),rawNorm,magSq,scaleFinal,'hyp'),cancelScale))
const crossEq=eq(RawY[0],RawY[1])
const crossSqEq=congr(z,sq(z),RawY[0],RawY[1])
const normY1=imul(NX,iN(sq(Y))),normY2=imul(NY,iN(sq(y)))
const keyLeft=imul(K,iN(sq(Y))),keyRight=imul(K,iN(sq(y)))
const common=mul(mul(d,sq(y)),sq(Y))
const middle=via(add(sq(RawY[0]),common),'ring',add(sq(RawY[1]),common),congr(z,add(z,common),sq(RawY[0]),sq(RawY[1]),crossSqEq),'ring')
const sameKey=iTrans(keyLeft,normY1,keyRight,iSym(normY1,keyLeft,iMulCong(NX,K,iN(sq(Y)),iN(sq(Y)),'hyp','ring')),
 iTrans(normY1,normY2,keyRight,middle,iMulCong(NY,K,iN(sq(y)),iN(sq(y)),'hyp','ring')))
lemma('pell_ratio_crosszero_norm',[d,x,y,X,Y,p,n],[ieq(NX,K),ieq(NY,K),crossEq],ieq(keyLeft,keyRight),sameKey)
const quite=ieq(imul(K,iN(a)),imul(K,iN(b)))
const mNZ=intro(mp(eq(0,m),ne(0,m,'hyp'),sym()))
const eqN=via(add(mul(a,n),0),'ring',add(mul(b,n),0),rw(p,0,'hyp',sym()),'ring')
const eqP=via(add(mul(a,p),0),'ring',add(mul(b,p),0),rw(n,0,zn,'hyp'),'ring')
const nNZ=intro(mp(eq(m,0),mNZ,rw(p,0,'hyp',rw(n,0,'hyp','ring'))))
const pNZ=intro(mp(eq(m,0),mNZ,rw(n,0,zn,rw(p,0,'hyp','ring'))))
const simpleKey=eq(add(mul(p,a),mul(n,b)),add(mul(n,a),mul(p,b)))
const cancelNE=via(simpleKey[2],rw(p,0,'hyp','ring'),simpleKey[1],sym(),rw(p,0,'hyp','ring'))
const cancelPE=via(simpleKey[1],rw(n,0,zn,'ring'),simpleKey[2],'hyp',rw(n,0,zn,'ring'))
const cancelN=mulCancel(a,b,n,cancelNE,nNZ)
const cancelP=mulCancel(a,b,p,cancelPE,pNZ)
lemma('pell_nonzero_norm_cancel',[p,n,a,b],[inorm(K),lt(0,m),quite],eq(a,b),
 have(simpleKey,via(quite[1],'ring',quite[2],'hyp','ring'),cases(eq(a,b),eq(p,0),cancelN,cancelP)))
const yStrict=ltLe(sq(y),sq(s(y)),sq(Y),use('square_succ_strict',y),sqLE(s(y),Y,'hyp'))
const eqYY=apply('pell_nonzero_norm_cancel',[p,n,sq(Y),sq(y)],['hyp','hyp',apply('pell_ratio_crosszero_norm',[d,x,y,X,Y,p,n])])
lemma('pell_cross_y_nonzero',[d,x,y,X,Y,p,n],[lt(y,Y),inorm(K),lt(0,m),ieq(NX,K),ieq(NY,K)],neg(crossEq),
 intro(conflict(sq(y),sq(Y),yStrict,fromEq(sq(Y),sq(y),eqYY))))
const quoEq=ieq([a,b],imul(iN(m),[u,vv]))
const normQ=inorm([u,vv])
const simpleQ=eq(add(a,mul(m,vv)),add(b,mul(m,u)))
const simplQ=via(quoEq[1],'ring',quoEq[2],'hyp','ring')
const magQ=add(u,vv)
const sp=neg(eq(u,0)),sn=neg(eq(vv,0))
const vZero=apply('pell_norm_zero_component',[u,vv])
const uBound=convert(mul(m,u),a,mul(m,u),add(b,mul(m,u)),witness(b,'ring'),'ring',via(add(a,mul(m,vv)),'ring',add(b,mul(m,u)),'hyp',rw(vv,0,vZero,'ring'))) // direct next
const uLeA=convert(mul(m,u),a,mul(m,u),add(b,mul(m,u)),witness(b,'ring'),'ring',via(add(b,mul(m,u)),'ring',add(a,mul(m,vv)),sym(),rw(vv,0,vZero,'ring')))
const vLeB=convert(mul(m,vv),b,mul(m,vv),add(a,mul(m,vv)),witness(a,'ring'),'ring',via(add(b,mul(m,u)),'hyp',rw(u,0,'hyp','ring')))
const mulLowerU=convert(u,mul(m,u),mul(1,u),mul(m,u),times(1,m,u,u,'hyp',refl(u)))
const mulLowerV=convert(vv,mul(m,vv),mul(1,vv),mul(m,vv),times(1,m,vv,vv,'hyp',refl(vv)))
const boundU=convert(magQ,add(a,b),u,a,trans(u,mul(m,u),a,mulLowerU,uLeA),rw(vv,0,vZero,'ring'),witness(b,'rfl'))
const boundV=convert(magQ,add(a,b),vv,b,trans(vv,mul(m,vv),b,mulLowerV,vLeB),rw(u,0,'hyp','ring'),witness(a,'ring'))
// The final right inequality is not equality, so use trans separately.
const boundU1=trans(magQ,a,add(a,b),convert(magQ,a,u,a,trans(u,mul(m,u),a,mulLowerU,uLeA),rw(vv,0,vZero,'ring'),'rfl'),witness(b,'rfl'))
const boundV1=trans(magQ,b,add(a,b),convert(magQ,b,vv,b,trans(vv,mul(m,vv),b,mulLowerV,vLeB),rw(u,0,'hyp','ring'),'rfl'),witness(a,'ring'))
lemma('pell_signed_quotient_bound',[p,n,a,b,u,vv],[lt(0,m),normQ,quoEq],le(magQ,add(a,b)),have(simpleQ,simplQ,cases(le(magQ,add(a,b)),eq(u,0),boundV1,boundU1)))
const magZero=eq(magQ,0)
const uq0=eqLE(u,0,trans(u,magQ,0,witness(vv,'rfl'),fromEq(magQ,0)),zero(u))
const vq0=eqLE(vv,0,trans(vv,magQ,0,witness(u,'ring'),fromEq(magQ,0)),zero(vv))
const equalAB=via(add(a,mul(m,vv)),'ring',add(b,mul(m,u)),'hyp','ring')
lemma('pell_signed_quotient_nonzero',[p,n,a,b,u,vv],[neg(eq(a,b)),quoEq],lt(0,magQ),
 have(simpleQ,simplQ,strict(0,magQ,zero(magQ),intro(have(magZero,sym(),have(eq(u,0),uq0,have(eq(vv,0),vq0,mp(eq(a,b),'hyp',via(simpleQ[1],rw(vv,0,'hyp','ring'),simpleQ[2],'hyp',rw(u,0,'hyp','ring'))))))))))
const magA=imag(A),magB=imag(B)
const normMag=[sq(magA),mul(d,sq(magB))]
const normCong=iSubCong(isq(A),iN(sq(magA)),imul(iN(d),isq(B)),imul(iN(d),iN(sq(magB))),apply('pell_norm_code_square_magnitude',A),iMulCong(iN(d),iN(d),isq(B),iN(sq(magB)),'ring',apply('pell_norm_code_square_magnitude',B)))
const magExpr=isub(iN(sq(magA)),imul(iN(d),iN(sq(magB))))
const magNorm=iTrans(normMag,normA,i1,iTrans(normMag,magExpr,normA,'ring',iSym(normA,magExpr,normCong)),'hyp')
lemma('pell_ratio_magnitude_norm',[d,a,b,c,e],[inorm(A),inorm(B),ieq(normA,i1)],eq(sq(magA),add(mul(d,sq(magB)),1)),via(ieq(normMag,i1)[1],'ring',ieq(normMag,i1)[2],magNorm,'ring'))
// A uniform finite search bound in terms of the externally realized interval power.
const limit=mul(add(add(sq(d),mul(2,d)),2),sq(T))
const xBound=trans(x,mul(d,y),mul(d,T),'hyp',times(d,d,y,T,refl(d),'hyp'))
const XBound=trans(X,mul(d,Y),mul(d,T),'hyp',times(d,d,Y,T,refl(d),'hyp'))
const rawXB=convert(add(...RawX),limit,add(add(mul(x,X),mul(d,mul(y,Y))),0),add(add(mul(sq(d),sq(T)),mul(d,sq(T))),mul(add(d,2),sq(T))),
 plus(add(mul(x,X),mul(d,mul(y,Y))),add(mul(sq(d),sq(T)),mul(d,sq(T))),0,mul(add(d,2),sq(T)),
 plus(mul(x,X),mul(sq(d),sq(T)),mul(d,mul(y,Y)),mul(d,sq(T)),
 convert(mul(x,X),mul(sq(d),sq(T)),mul(x,X),mul(mul(d,T),mul(d,T)),times(x,mul(d,T),X,mul(d,T),xBound,XBound)),
 times(d,d,mul(y,Y),sq(T),refl(d),times(y,T,Y,T,'hyp','hyp'))),zero(mul(add(d,2),sq(T)))),'ring','ring')
const rawYB=convert(add(...RawY),limit,add(add(mul(x,Y),mul(X,y)),0),add(add(mul(d,sq(T)),mul(d,sq(T))),mul(add(sq(d),2),sq(T))),
 plus(add(mul(x,Y),mul(X,y)),add(mul(d,sq(T)),mul(d,sq(T))),0,mul(add(sq(d),2),sq(T)),
 plus(mul(x,Y),mul(d,sq(T)),mul(X,y),mul(d,sq(T)),
 convert(mul(x,Y),mul(d,sq(T)),mul(x,Y),mul(mul(d,T),T),times(x,mul(d,T),Y,T,xBound,'hyp')),
 convert(mul(X,y),mul(d,sq(T)),mul(X,y),mul(mul(d,T),T),times(X,mul(d,T),y,T,XBound,'hyp'))),zero(mul(add(sq(d),2),sq(T)))),'ring','ring')
lemma('pell_ratio_raw_bounds',[d,x,y,X,Y,T],[le(y,T),le(Y,T),le(x,mul(d,y)),le(X,mul(d,Y))],and(le(add(...RawX),limit),le(add(...RawY),limit)),both(rawXB,rawYB))
const results=conj(le(imag(A),limit),le(imag(B),limit),lt(0,imag(B)),eq(sq(imag(A)),add(mul(d,sq(imag(B))),1)))
const aQ=and(inorm(A),ieq(RawX,scaledX)),bQ=and(inorm(B),ieq(RawY,scaledY))
const wrap=exists([u,vv],conj(le(u,limit),le(vv,limit),lt(0,vv),eq(sq(u),add(mul(d,sq(vv)),1))))
const xMB=M(m,x,X),yMB=M(m,y,Y),rawXM=M(m,...RawX),rawYM=M(m,...RawY)
const normRaw=ieq(rawNorm,magSq),normQ1=ieq(normA,i1)
const finalWitness=witnesses([imag(A),imag(B)],pack(
 trans(imag(A),add(...RawX),limit,apply('pell_signed_quotient_bound',[p,n,...RawX,...A]),'hyp'),
 trans(imag(B),add(...RawY),limit,apply('pell_signed_quotient_bound',[p,n,...RawY,...B]),'hyp'),
 apply('pell_signed_quotient_nonzero',[p,n,...RawY,...B]),apply('pell_ratio_magnitude_norm',[d,...A,...B])))
const finalProof=have(xMB,apply('pell_equal_residue_mod',[p,n,x,X,r,q,Q]),
 have(yMB,apply('pell_equal_residue_mod',[p,n,y,Y,t,w,W]),
 unpack([rawXM,rawYM],apply('pell_ratio_cross_mod',[d,x,y,X,Y,p,n]),
 have(normRaw,apply('pell_ratio_raw_norm',[d,x,y,X,Y,p,n]),
 have(neg(crossEq),apply('pell_cross_y_nonzero',[d,x,y,X,Y,p,n]),
 unpack([le(add(...RawX),limit),le(add(...RawY),limit)],apply('pell_ratio_raw_bounds',[d,x,y,X,Y,T]),
 obtainAll(A,aQ,apply('pell_signed_quotient',[p,n,...RawX]),unpack([inorm(A),ieq(RawX,scaledX)],'hyp',
 obtainAll(B,bQ,apply('pell_signed_quotient',[p,n,...RawY]),unpack([inorm(B),ieq(RawY,scaledY)],'hyp',
 have(normQ1,apply('pell_ratio_norm_divided',[d,x,y,X,Y,p,n,...A,...B]),finalWitness)))))))))))
const finalHs=[lt(y,Y),le(y,T),le(Y,T),le(x,mul(d,y)),le(X,mul(d,Y)),Knorm(d,x,y,p,n),Knorm(d,X,Y,p,n),D(x,m,q,r),D(y,m,w,t),D(X,m,Q,r),D(Y,m,W,t)]
lemma('pell_ratio_bounded_solution',[d,T,x,y,X,Y,p,n,r,t,q,w,Q,W],finalHs,wrap,
 unpack([inorm(K),ieq(NX,K),lt(0,m),lt(m,add(mul(4,d),2))],'hyp',
 unpack([inorm(K),ieq(NY,K),lt(0,m),lt(m,add(mul(4,d),2))],'hyp',finalProof)))
