import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,conj,every,lemma,pack,use,apply,request,have,intro,mp,via,sym,rw,both,left,right,unpack,absurd,cases,gens,replace,gap,witness} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,notLe,notLt,conflict,weaken,plusLt,ltLe,convert,change,strict,ne,posMul,succLe} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [c,d,x,y,z,w,n,a,b]=vars('c d x y z w n a b');const sq=t=>mul(t,t),sc=(a,x)=>mul(mul(a,x),x),mix=(a,x,z)=>mul(a,mul(x,z));
const xy=le(sc(c,x),sc(d,y)),zw=le(sc(c,z),sc(d,w));
const cs=(c,a,b,p)=>times(mul(c,a),mul(c,b),a,b,times(c,c,a,b,refl(c),p),p);
lemma('quad_sqle_of_le',[c,d,x,y,z,w],[le(z,x),le(y,w),xy],zw,trans(sc(c,z),sc(c,x),sc(d,w),cs(c,z,x,'hyp'),trans(sc(c,x),sc(d,y),sc(d,w),'hyp',cs(d,y,w,'hyp'))));
lemma('quad_sq_cancel',[a,b],[le(sq(a),sq(b))],le(a,b),notLt(b,a,intro(conflict(sq(b),sq(a),ltLe(sq(b),sq(s(b)),sq(a),use('square_succ_strict',b),times(s(b),a,s(b),a,'hyp','hyp')),'hyp'))));
const mixed=apply('quad_sq_cancel',[mix(c,x,z),mix(d,y,w)],[convert(sq(mix(c,x,z)),sq(mix(d,y,w)),mul(sc(c,x),sc(c,z)),mul(sc(d,y),sc(d,w)),times(sc(c,x),sc(d,y),sc(c,z),sc(d,w),'hyp','hyp'))]);
lemma('quad_sqle_mixed',[c,d,x,y,z,w],[xy,zw],le(mix(c,x,z),mix(d,y,w)),mixed);
const L=(c,x,z)=>add(add(sc(c,x),sc(c,z)),mul(2,mix(c,x,z)));
const aligned=plus(add(sc(c,x),sc(c,z)),add(sc(d,y),sc(d,w)),mul(2,mix(c,x,z)),mul(2,mix(d,y,w)),plus(sc(c,x),sc(d,y),sc(c,z),sc(d,w),'hyp','hyp'),times(2,2,mix(c,x,z),mix(d,y,w),refl(2),apply('quad_sqle_mixed',[c,d,x,y,z,w])));
lemma('quad_sqle_add',[c,d,x,y,z,w],[xy,zw],le(sc(c,add(x,z)),sc(d,add(y,w))),convert(sc(c,add(x,z)),sc(d,add(y,w)),L(c,x,z),L(d,y,w),aligned));
lemma('quad_sqle_smul',[c,d,x,y,n],[xy],le(sc(c,mul(n,x)),sc(d,mul(n,y))),convert(sc(c,mul(n,x)),sc(d,mul(n,y)),mul(sq(n),sc(c,x)),mul(sq(n),sc(d,y)),times(sq(n),sq(n),sc(c,x),sc(d,y),refl(sq(n)),'hyp')));
const revXY=le(sc(d,y),sc(c,x)),hsum=le(sc(c,add(x,z)),sc(d,add(y,w)));
const weaker=weaken(sc(d,w),sc(c,z));
const mixrev=apply('quad_sqle_mixed',[d,c,y,x,w,z],['hyp',weaker]);
const strictSum=plusLt(sc(d,w),sc(c,z),sc(d,y),sc(c,x),'hyp','hyp');
const fullStrict=plusLt(add(sc(d,w),sc(d,y)),add(sc(c,z),sc(c,x)),mul(2,mix(d,y,w)),mul(2,mix(c,x,z)),strictSum,times(2,2,mix(d,y,w),mix(c,x,z),refl(2),mixrev));
const strictConverted=convert(s(sc(d,add(y,w))),sc(c,add(x,z)),s(add(add(sc(d,w),sc(d,y)),mul(2,mix(d,y,w)))),add(add(sc(c,z),sc(c,x)),mul(2,mix(c,x,z))),fullStrict);
lemma('quad_sqle_cancel',[c,d,x,y,z,w],[revXY,hsum],zw,notLt(sc(d,w),sc(c,z),intro(conflict(sc(d,add(y,w)),sc(c,add(x,z)),strictConverted,'hyp'))));
const code=()=>vars('p n'),R=code(),I=code(),[rp,rn]=R,[ip,in_]=I,[p,q,u,vv]=vars('p q u v')
const normal=([p,n])=>eq(mul(p,n),0),bal=([p,n],[u,v])=>eq(add(p,v),add(n,u))
const S=(a,c,b,d)=>le(sc(c,a),sc(d,b))
const parts=(d,[p,n],[q,m])=>[either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),S(n,1,q,d)),imp(neg(eq(m,0)),S(m,d,p,1))]
const NN=(d,A,B)=>conj(...parts(d,A,B))
lemma('qadd_normal_split',[p,q],[normal([p,q])],either(eq(p,0),eq(q,0)),intro(cases(eq(q,0),eq(p,0),absurd(mp(eq(p,0),'hyp')),['dne',intro(mp(eq(0,mul(p,q)),ne(0,mul(p,q),posMul(p,q,pos(p),pos(q))),sym()))])))
lemma('qadd_normal_neg',[p,q],[normal([p,q]),neg(eq(q,0))],eq(p,0),['dne',intro(mp(eq(q,0),'hyp',mp(neg(eq(p,0)),apply('qadd_normal_split',[p,q]),'hyp')))])
const nzPos=(A,h='hyp')=>apply('qadd_normal_neg',A,['hyp',h])
lemma('qadd_read_neg',[p,q,u,vv],[bal([p,q],[u,vv]),eq(u,0)],eq(q,add(p,vv)),via(add(q,0),'ring',sym(change(t=>eq(add(p,vv),add(q,t)),u,0,'hyp','hyp'))))
lemma('qadd_read_pos',[p,q,u,vv],[bal([p,q],[u,vv]),eq(vv,0)],eq(p,add(q,u)),via(add(p,0),'ring',change(t=>eq(add(p,t),add(q,u)),vv,0,'hyp','hyp')))
const mPrem=[S(y,d,x,1),S(z,1,w,d),normal(R),normal(I),bal([x,z],R),bal([w,y],I)]
const reEq=eq(z,add(x,rn)), imEq=eq(y,add(w,in_))
const pStrict=convert(s(x),z,add(x,1),add(x,rn),plus(x,x,1,rn,refl(x),pos(rn)),'ring',sym())
const zStrict=ltLe(sq(x),sq(s(x)),sq(z),use('square_succ_strict',x),times(s(x),z,s(x),z,pStrict,pStrict))
const wLe=convert(w,y,add(w,0),add(w,in_),plus(w,w,0,in_,refl(w),zero(in_)),'ring',sym())
const other=trans(sq(z),sc(d,w),sq(x),convert(sq(z),sc(d,w),sc(1,z),sc(d,w),'hyp'),trans(sc(d,w),sc(d,y),sq(x),times(mul(d,w),mul(d,y),w,y,times(d,d,w,y,refl(d),wLe),wLe),convert(sc(d,y),sq(x),sc(d,y),sc(1,x),'hyp')))
lemma('qadd_mixed_contra',[d,x,y,z,w,rn,in_],[S(y,d,x,1),S(z,1,w,d),reEq,imEq,neg(eq(rn,0))],'bot',conflict(sq(x),sq(z),zStrict,other))
const reRead=apply('qadd_read_neg',[x,z,rp,rn]),imRead=apply('qadd_read_neg',[w,y,ip,in_])
const rePos=apply('qadd_read_pos',[x,z,rp,rn]),imPos=apply('qadd_read_pos',[w,y,ip,in_])
const mnz=neg(eq(rn,0)),inz=neg(eq(in_,0)),in0=eq(in_,0),rn0=eq(rn,0),rp0=eq(rp,0),ip0=eq(ip,0)
lemma('qadd_mixed_no_double',[d,x,y,z,w,...R,...I],mPrem.concat([mnz]),in0,
 ['dne',intro(have(rp0,nzPos(R),have(ip0,nzPos(I),have(reEq,reRead,have(imEq,imRead,apply('qadd_mixed_contra',[d,x,y,z,w,rn,in_]))))))])
const args=[d,x,y,z,w,...R,...I]
const noDouble=apply('qadd_mixed_no_double',args)
const outR=S(rn,1,ip,d),outI=S(in_,d,rp,1)
const rProof=intro(have(rp0,nzPos(R),have(in0,noDouble,have(reEq,reRead,have(eq(w,add(y,ip)),imPos,apply('quad_sqle_cancel',[1,d,x,y,rn,ip],['hyp',change(t=>S(add(x,rn),1,t,d),w,add(y,ip),'hyp',change(t=>S(t,1,w,d),z,add(x,rn),'hyp','hyp'))]))))))
const rnZero=['dne',intro(mp(in0,'hyp',noDouble))]
const iProof=intro(have(ip0,nzPos(I),have(rn0,rnZero,have(eq(x,add(z,rp)),rePos,have(imEq,imRead,apply('quad_sqle_cancel',[d,1,w,z,in_,rp],['hyp',change(t=>S(add(w,in_),d,t,1),x,add(z,rp),'hyp',change(t=>S(t,d,x,1),y,add(w,in_),'hyp','hyp'))]))))))
lemma('qadd_mixed_full',args,mPrem,NN(d,R,I),pack(intro(noDouble),rProof,iProof))
// Positive raw coordinates remain nonnegative after signed normalization.
lemma('qadd_one_positive',[p,u,vv],[normal([u,vv]),bal([p,0],[u,vv])],conj(eq(vv,0),eq(u,p)),
 have(eq(vv,0),['dne',intro(have(eq(u,0),nzPos([u,vv]),have(eq(0,add(p,vv)),apply('qadd_read_neg',[p,0,u,vv]),
 conflict(0,vv,pos(vv),convert(vv,0,add(0,vv),add(p,vv),plus(0,p,vv,vv,zero(p),refl(vv)),'ring',sym())))))],both('hyp',via(add(0,u),'ring',sym(apply('qadd_read_pos',[p,0,u,vv]))))))
const qRaw=vars('rawP rawN rawQ'),[P,N,Q]=qRaw
const quadPos=(x,y)=>apply('qadd_one_positive',[x,...y])
const quadrLeft=[normal(R),normal(I),bal([P,N],R),bal([Q,0],I),S(N,1,Q,d)]
const qup=eq(ip,Q)
const nLe=convert(rn,N,add(0,rn),add(P,rn),plus(0,P,rn,rn,zero(P),refl(rn)),'ring',sym())
lemma('qadd_left_quadrant',[d,P,N,Q,...R,...I],quadrLeft,NN(d,R,I),
 unpack([in0,qup],quadPos(Q,I),pack(intro('hyp'),intro(have(rp0,nzPos(R),have(eq(N,add(P,rn)),apply('qadd_read_neg',[P,N,...R]),apply('quad_sqle_of_le',[1,d,N,Q,rn,ip],[nLe,fromEq(Q,ip,sym()),'hyp'])))),intro(absurd(mp(in0,'hyp','hyp'))))))
const quadrRight=[normal(R),normal(I),bal([P,0],R),bal([Q,N],I),S(N,d,P,1)]
const rup=eq(rp,P)
const mLe=convert(in_,N,add(0,in_),add(Q,in_),plus(0,Q,in_,in_,zero(Q),refl(in_)),'ring',sym())
lemma('qadd_right_quadrant',[d,P,N,Q,...R,...I],quadrRight,NN(d,R,I),
 unpack([rn0,rup],quadPos(P,R),pack(intro(absurd(mp(rn0,'hyp','hyp'))),intro(absurd(mp(rn0,'hyp','hyp'))),intro(have(ip0,nzPos(I),have(eq(N,add(Q,in_)),apply('qadd_read_neg',[Q,N,...I]),apply('quad_sqle_of_le',[d,1,N,P,in_,rp],[mLe,fromEq(P,rp,sym()),'hyp'])))))))
lemma('qadd_both_positive',[d,P,Q,...R,...I],[normal(R),normal(I),bal([P,0],R),bal([Q,0],I)],NN(d,R,I),
 unpack([rn0,rup],quadPos(P,R),unpack([in0,qup],quadPos(Q,I),pack(intro('hyp'),intro(absurd(mp(rn0,'hyp','hyp'))),intro(absurd(mp(in0,'hyp','hyp')))))))
const AA=([a,b])=>[ [0,a],[b,0] ],BB=([a,b])=>[ [a,0],[0,b] ],PP=([a,b])=>[ [a,0],[b,0] ]
const nleft=NN(d,...AA([x,y])),nright=NN(d,...BB([x,y]))
lemma('qadd_extract_left',[d,x,y],[nleft],S(x,1,y,d),
 unpack(parts(d,...AA([x,y])),'hyp',cases(S(x,1,y,d),eq(x,0),rw(x,0,'hyp',change(t=>le(t,sc(d,y)),0,sc(1,0),'ring',zero(sc(d,y)))),mp(neg(eq(x,0)),'hyp','hyp'))))
lemma('qadd_extract_right',[d,x,y],[nright],S(y,d,x,1),
 unpack(parts(d,...BB([x,y])),'hyp',cases(S(y,d,x,1),eq(y,0),rw(y,0,'hyp',change(t=>le(t,sc(1,x)),0,sc(d,0),'ring',zero(sc(1,x)))),mp(neg(eq(y,0)),'hyp','hyp'))))
const addC=([p,n],[q,m])=>[add(p,q),add(n,m)]
const typ={P:PP,L:AA,R:BB}
const allargs=[d,x,y,z,w,...R,...I]
const moveBal=(raw,simple,out)=>change(t=>bal([simple[0],t],out),raw[1],simple[1],'ring',change(t=>bal([t,raw[1]],out),raw[0],simple[0],'ring','hyp'))
const addBound=(left,right)=>left===0?convert(right,add(left,right),add(0,right),add(left,right),plus(0,left,right,right,zero(left),refl(right))):convert(left,add(left,right),add(left,0),add(left,right),plus(left,left,0,right,refl(left),zero(right)))
const addLeLeft=(a,b)=>convert(a,add(a,b),add(a,0),add(a,b),plus(a,a,0,b,refl(a),zero(b)))
const addLeRight=(a,b)=>convert(b,add(a,b),add(0,b),add(a,b),plus(0,a,b,b,zero(a),refl(b)))
const lx=apply('qadd_extract_left',[d,x,y]),lz=apply('qadd_extract_left',[d,z,w]),rx=apply('qadd_extract_right',[d,x,y]),rz=apply('qadd_extract_right',[d,z,w])
for(const a of ['P','L','R']) for(const b of ['P','L','R']){
 const [X,Y]=typ[a]([x,y]),[Z,W]=typ[b]([z,w]),rawR=addC(X,Z),rawI=addC(Y,W)
 const prem=[NN(d,X,Y),NN(d,Z,W),normal(R),normal(I),bal(rawR,R),bal(rawI,I)]
 const useCase=(name,args,rr,ii,extra=[])=>apply(name,args,['hyp','hyp',moveBal(rawR,rr,R),moveBal(rawI,ii,I),...extra])
 const sumX=add(x,z),sumY=add(y,w)
 let proof
 switch(a+b){
 case 'PP':proof=useCase('qadd_both_positive',[d,sumX,sumY,...R,...I],[sumX,0],[sumY,0]);break
 case 'PL':proof=useCase('qadd_left_quadrant',[d,x,z,sumY,...R,...I],[x,z],[sumY,0],[apply('quad_sqle_of_le',[1,d,z,w,z,sumY],[refl(z),addLeRight(y,w),lz])]);break
 case 'LP':proof=useCase('qadd_left_quadrant',[d,z,x,sumY,...R,...I],[z,x],[sumY,0],[apply('quad_sqle_of_le',[1,d,x,y,x,sumY],[refl(x),addLeLeft(y,w),lx])]);break
 case 'LL':proof=useCase('qadd_left_quadrant',[d,0,sumX,sumY,...R,...I],[0,sumX],[sumY,0],[apply('quad_sqle_add',[1,d,x,y,z,w],[lx,lz])]);break
 case 'PR':proof=useCase('qadd_right_quadrant',[d,sumX,w,y,...R,...I],[sumX,0],[y,w],[apply('quad_sqle_of_le',[d,1,w,z,w,sumX],[refl(w),addLeRight(x,z),rz])]);break
 case 'RP':proof=useCase('qadd_right_quadrant',[d,sumX,y,w,...R,...I],[sumX,0],[w,y],[apply('quad_sqle_of_le',[d,1,y,x,y,sumX],[refl(y),addLeLeft(x,z),rx])]);break
 case 'RR':proof=useCase('qadd_right_quadrant',[d,sumX,sumY,0,...R,...I],[sumX,0],[0,sumY],[apply('quad_sqle_add',[d,1,y,x,w,z],[rx,rz])]);break
 case 'RL':proof=apply('qadd_mixed_full',[d,x,y,z,w,...R,...I],[rx,lz,'hyp','hyp',moveBal(rawR,[x,z],R),moveBal(rawI,[w,y],I)]);break
 case 'LR':proof=apply('qadd_mixed_full',[d,z,w,x,y,...R,...I],[rz,lx,'hyp','hyp',moveBal(rawR,[z,x],R),moveBal(rawI,[y,w],I)]);break
 }
 lemma('qadd_case_'+(a+b).toLowerCase(),allargs,prem,NN(d,R,I),proof)
}
const H=code(),J=code(),K=code(),LC=code()
const inputPrem=[normal(H),normal(J),normal(K),normal(LC),NN(d,H,J),NN(d,K,LC),normal(R),normal(I),bal(addC(H,K),R),bal(addC(J,LC),I)]
const cate=(kind,X,Y)=>kind==='P'?{vals:[X[0],Y[0]],zs:[X[1],Y[1]]}:kind==='L'?{vals:[X[1],Y[0]],zs:[X[0],Y[1]]}:{vals:[X[0],Y[1]],zs:[X[1],Y[0]]}
const subZero=(formula,zs)=>{
 let map=new Map(),proof='hyp'
 for(const z of zs){const before=new Map(map);proof=change(t=>replace(formula,new Map([...before,[z,t]])),z,0,'hyp',proof);map.set(z,0)}
 return [replace(formula,map),proof]
}
const applyCase=(a,b)=>{
 const f=cate(a,H,J),g=cate(b,K,LC),zs=[...f.zs,...g.zs]
 let proof=apply('qadd_case_'+(a+b).toLowerCase(),[d,...f.vals,...g.vals,...R,...I])
 for(const h of [NN(d,H,J),NN(d,K,LC),bal(addC(H,K),R),bal(addC(J,LC),I)].reverse()){const [formula,prf]=subZero(h,zs);proof=have(formula,prf,proof)}
 return proof
}
const splitCat=(X,Y,k)=>{
 const [xp,xn]=X,[yp,yn]=Y
 return cases(NN(d,R,I),eq(xn,0),
 cases(NN(d,R,I),eq(yn,0),k('P'),have(eq(yp,0),nzPos(Y),k('R'))),
 have(eq(yn,0),mp(neg(eq(xn,0)),left(conj(...parts(d,X,Y).slice(1))),'hyp'),have(eq(xp,0),nzPos(X),k('L'))))
}
lemma('qadd_full',[d,...H,...J,...K,...LC,...R,...I],inputPrem,NN(d,R,I),splitCat(H,J,a=>splitCat(K,LC,b=>applyCase(a,b))))

{
const [a,b,c,d,k,l,x,y,z,w]=vars('a b c d k l x y z w');
const cross=(a,b,c,d)=>add(mul(a,d),mul(b,c)),parallel=(a,b,c,d)=>add(mul(a,c),mul(b,d));
lemma('quad_sqle_cross',[a,b,c,d],[le(a,b),le(c,d)],le(cross(a,b,c,d),parallel(a,b,c,d)),gap(k,a,b,gap(l,c,d,witness(mul(k,l),rw(b,add(a,k),sym(),rw(d,add(c,l),sym()))))));
const sc=(a,x)=>mul(mul(a,x),x),L=add(mul(x,w),mul(y,z)),R=add(mul(x,z),mul(mul(d,y),w));const A=sc(1,x),B=sc(d,y),C=sc(1,z),D=sc(d,w),P=sc(1,R),Q=sc(d,L),X=cross(A,B,C,D),Y=parallel(A,B,C,D);
const crossBound=(a,b,c,d)=>apply('quad_sqle_cross',[a,b,c,d]);
const same=(A1,B1,C1,D1)=>cancel(Q,P,X,convert(add(Q,X),add(P,X),add(cross(A1,B1,C1,D1),Q),add(parallel(A1,B1,C1,D1),Q),plus(cross(A1,B1,C1,D1),parallel(A1,B1,C1,D1),Q,Q,crossBound(A1,B1,C1,D1),refl(Q))));
const mixed=(A1,B1,C1,D1)=>cancel(P,Q,Y,convert(add(P,Y),add(Q,Y),add(cross(A1,B1,C1,D1),P),add(parallel(A1,B1,C1,D1),P),plus(cross(A1,B1,C1,D1),parallel(A1,B1,C1,D1),P,P,crossBound(A1,B1,C1,D1),refl(P))));
const vs=[d,x,y,z,w];lemma('quad_sqlemul_0',vs,[le(A,B),le(C,D)],le(Q,P),same(A,B,C,D));lemma('quad_sqlemul_1',vs,[le(A,B),le(D,C)],le(P,Q),mixed(A,B,D,C));lemma('quad_sqlemul_2',vs,[le(B,A),le(C,D)],le(P,Q),mixed(B,A,C,D));lemma('quad_sqlemul_3',vs,[le(B,A),le(D,C)],le(Q,P),same(B,A,D,C));

}
const scale=(n,[p,q])=>[mul(n,p),mul(n,q)]
const CA=code(),CB=code(),[ca,cn]=CA,[cb,cm]=CB
const N0=NN(d,CA,CB), scaledN=NN(d,scale(n,CA),scale(n,CB))
const factorNZ=(n,z)=>intro(mp(eq(mul(n,z),0),'hyp',rw(z,0,'hyp','ring')))
const scFirst=intro(have(neg(eq(cn,0)),factorNZ(n,cn),rw(cm,0,mp(neg(eq(cn,0)),'hyp','hyp'),'ring')))
const scLeft=intro(have(neg(eq(cn,0)),factorNZ(n,cn),apply('quad_sqle_smul',[1,d,cn,cb,n],[mp(neg(eq(cn,0)),'hyp','hyp')])))
const scRight=intro(have(neg(eq(cm,0)),factorNZ(n,cm),apply('quad_sqle_smul',[d,1,cm,ca,n],[mp(neg(eq(cm,0)),'hyp','hyp')])))
lemma('qmul_scalar_raw',[d,n,...CA,...CB],[N0],scaledN,unpack(parts(d,CA,CB),'hyp',pack(scFirst,scLeft,scRight)))
lemma('qmul_scaled_normal',[n,...CA],[normal(CA)],normal(scale(n,CA)),via(mul(mul(n,n),mul(ca,cn)),'ring',rw(mul(ca,cn),0,'hyp','ring')))
const sqrtN=NN(d,scale(d,CB),CA)
const sqrFirst=intro(have(neg(eq(cm,0)),factorNZ(d,cm),['dne',intro(mp(eq(cm,0),'hyp',mp(neg(eq(cn,0)),'hyp','hyp')))]))
const sqrLeft=intro(have(neg(eq(cm,0)),factorNZ(d,cm),convert(sc(1,mul(d,cm)),sc(d,ca),mul(d,sc(d,cm)),mul(d,sc(1,ca)),times(d,d,sc(d,cm),sc(1,ca),refl(d),mp(neg(eq(cm,0)),'hyp','hyp')))))
const sqrRight=intro(convert(sc(d,cn),sc(1,mul(d,cb)),mul(d,sc(1,cn)),mul(d,sc(d,cb)),times(d,d,sc(1,cn),sc(d,cb),refl(d),mp(neg(eq(cn,0)),'hyp','hyp'))))
lemma('qmul_sqrt_raw',[d,...CA,...CB],[N0],sqrtN,unpack(parts(d,CA,CB),'hyp',pack(sqrFirst,sqrLeft,sqrRight)))
const rawMulC=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))]
const prodC=(d,A,B,U,V)=>[addC(rawMulC(A,U),rawMulC(rawMulC([d,0],B),V)),addC(rawMulC(A,V),rawMulC(B,U))]
const prod=prodC(d,[x,0],[y,0],CA,CB)
const xpA=scale(x,CA),xpB=scale(x,CB),ypA=scale(y,scale(d,CB)),ypB=scale(y,CA)
const normScale=(n,A,h='hyp')=>apply('qmul_scaled_normal',[n,...A],[h])
const nnScale=(n,A,B,h='hyp')=>apply('qmul_scalar_raw',[d,n,...A,...B],[h])
const sqrtProof=apply('qmul_sqrt_raw',[d,...CA,...CB])
lemma('qmul_positive_left',[d,x,y,...CA,...CB,...R,...I],
 [normal(CA),normal(CB),N0,normal(R),normal(I),bal(prod[0],R),bal(prod[1],I)],NN(d,R,I),
 apply('qadd_full',[d,...xpA,...xpB,...ypA,...ypB,...R,...I],[
 normScale(x,CA),normScale(x,CB),normScale(y,scale(d,CB),normScale(d,CB)),normScale(y,CA),
 nnScale(x,CA,CB),nnScale(y,scale(d,CB),CA,sqrtProof),'hyp','hyp',
 moveBal(prod[0],addC(xpA,ypA),R),moveBal(prod[1],addC(xpB,ypB),I)]))
const rmag=add(mul(x,z),mul(mul(d,y),w)),imag=add(mul(x,w),mul(y,z))
const margs=[d,x,y,z,w,...R,...I]
for(const a of ['L','R']) for(const b of ['L','R']){
 const [X,Y]=typ[a]([x,y]),[Z,W]=typ[b]([z,w]),pr=prodC(d,X,Y,Z,W)
 const prem=[NN(d,X,Y),NN(d,Z,W),normal(R),normal(I),bal(pr[0],R),bal(pr[1],I)]
 const h1=a==='L'?lx:rx,h2=b==='L'?lz:rz
 const index=(a==='L'?0:2)+(b==='L'?0:1),ineq=apply('quad_sqlemul_'+index,[d,x,y,z,w],[h1,h2])
 let proof
 if(a===b)proof=apply('qadd_right_quadrant',[d,rmag,imag,0,...R,...I],['hyp','hyp',moveBal(pr[0],[rmag,0],R),moveBal(pr[1],[0,imag],I),ineq])
 else proof=apply('qadd_left_quadrant',[d,0,rmag,imag,...R,...I],['hyp','hyp',moveBal(pr[0],[0,rmag],R),moveBal(pr[1],[imag,0],I),ineq])
 lemma('qmul_case_'+(a+b).toLowerCase(),margs,prem,NN(d,R,I),proof)
}
const fullProd=prodC(d,H,J,K,LC)
const fullPrem=[normal(H),normal(J),normal(K),normal(LC),NN(d,H,J),NN(d,K,LC),normal(R),normal(I),bal(fullProd[0],R),bal(fullProd[1],I)]
const applyMulCase=(a,b)=>{
 const f=cate(a,H,J),g=cate(b,K,LC),zs=[...f.zs,...g.zs]
 const [X,Y]=typ[a](f.vals),[Z,W]=typ[b](g.vals),pr=prodC(d,X,Y,Z,W)
 let proof
 if(a==='P'){
  proof=apply('qmul_positive_left',[d,...f.vals,...Z,...W,...R,...I],[
   'hyp','hyp','hyp','hyp','hyp','hyp','hyp'])
 }else if(b==='P'){
  const revProd=prodC(d,Z,W,X,Y)
  proof=apply('qmul_positive_left',[d,...g.vals,...X,...Y,...R,...I],[
   'hyp','hyp','hyp','hyp','hyp',moveBal(pr[0],revProd[0],R),moveBal(pr[1],revProd[1],I)])
 }else proof=apply('qmul_case_'+(a+b).toLowerCase(),[d,...f.vals,...g.vals,...R,...I])
 for(const h of [normal(H),normal(J),normal(K),normal(LC),NN(d,H,J),NN(d,K,LC),bal(fullProd[0],R),bal(fullProd[1],I)].reverse()){
  const [formula,prf]=subZero(h,zs);proof=have(formula,prf,proof)
 }
 return proof
}
lemma('qmul_full',[d,...H,...J,...K,...LC,...R,...I],fullPrem,NN(d,R,I),splitCat(H,J,a=>splitCat(K,LC,b=>applyMulCase(a,b))))
const names=['qmul_scalar_raw','qmul_sqrt_raw','qmul_full']
lemma('scope_zsqrtd_nonneg_mul',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))))
const proof=request('scope_zsqrtd_nonneg_mul'),task=['pa',proof[1],'?'];const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
