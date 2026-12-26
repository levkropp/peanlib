import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,cells} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {modEq as Mod, remainder as Rem, division as Div} from '../tools/graphs.mjs'
import {divides as dvd,either} from '../tools/sequence.mjs'
import {mtrans,msym,changeM,sameMod} from '../tools/modular.mjs'
import {readR,residuesEqual} from '../tools/mod-order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [a,d,n,i,u,vv,x,y,z,w,r,t,ax,bx,ay,by,cx,dx,cy,dy,L,M,U,V,P,Q]=vars('a d n i u v x y z w r t ax bx ay by cx dx cy dy L M U V P Q');
const f=(x,y)=>add(mul(x,a),mul(d,y)),g=(x,y)=>add(x,mul(y,a));
function graph(a,d,n,x,y){const [A,B,C,D,I,X,Y]=vars('codeX strideX codeY strideY index xValue yValue'),Xc=cells(A,B),Yc=cells(C,D),f=(x,y)=>add(mul(x,a),mul(d,y)),g=(x,y)=>add(x,mul(y,a));return exists([A,B,C,D],conj(Xc(0,1),Yc(0,0),every([I,X,Y],impl(lt(I,n),Xc(I,X),Yc(I,Y),and(Xc(s(I),f(X,Y)),Yc(s(I),g(X,Y))))),Xc(n,x),Yc(n,y)))}
const F=(n,x,y)=>graph(a,d,n,x,y),X=cells(ax,bx),Y=cells(ay,by),XX=cells(cx,dx),YY=cells(cy,dy),next=(X,Y,i,u,v)=>and(X(s(i),f(u,v)),Y(s(i),g(u,v))),rule=(X,Y,n)=>{const [j,k,l]=vars('j k l');return every([j,k,l],impl(lt(j,n),X(j,k),Y(j,l),next(X,Y,j,k,l)))},pieces=(X,Y,n,x,y)=>[X(0,1),Y(0,0),rule(X,Y,n),X(n,x),Y(n,y)];
const open=(n,x,y,body,proof='hyp')=>obtainAll([ax,bx,ay,by],conj(...pieces(X,Y,n,x,y)),proof,unpack(pieces(X,Y,n,x,y),'hyp',body));
const at=(n,j,x,y,p,h,k)=>{const [I,U,V]=vars('I U V');return invoke([I,U,V],[lt(I,n),X(I,U),Y(I,V)],next(X,Y,I,U,V),[j,x,y],[p,h,k]);}
const initX=both(witness(0),witness(0)),initY=both(witness(1),witness(0));const initRule=gens([i,u,vv],intros(3,absurd(conflict(i,0,'hyp',zero(i)))));
lemma('pell_pair_start',[a,d],[],F(0,1,0),witnesses([1,1,0,1],pack(initX,initY,initRule,initX,initY)));
lemma('pell_pair_zero',[a,d,x,y],[F(0,x,y)],and(eq(x,1),eq(y,0)),open(0,x,y,both(sameEntry(ax,bx,0,x,1),sameEntry(ay,by,0,y,0))));
const copyX=(i,u,p,h)=>copyEntry(ax,bx,cx,dx,s(n),i,u,p,h),copyY=(i,u,p,h)=>copyEntry(ay,by,cy,dy,s(n),i,u,p,h);
const oldX=readBack(ax,bx,cx,dx,s(n),i,u,'hyp'),oldY=readBack(ay,by,cy,dy,s(n),i,vv,'hyp');
const oldRule=at(n,i,u,vv,'hyp',oldX,oldY);
const prevStep=have(lt(i,n),strict(i,n,unsucc(i,n)),both(copyX(s(i),f(u,vv),succLe(s(i),n),left(Y(s(i),g(u,vv)),oldRule)),copyY(s(i),g(u,vv),succLe(s(i),n),right(X(s(i),f(u,vv)),oldRule))));
const lastX=change(t=>XX(t,u),i,n,'hyp','hyp'),lastY=change(t=>YY(t,vv),i,n,'hyp','hyp');
const eqLastX= sameEntry(cx,dx,n,x,u,copyX(n,x,refl(s(n))),lastX),ey=sameEntry(cy,dy,n,y,vv,copyY(n,y,refl(s(n))),lastY);
const last=change(t=>next(XX,YY,t,u,vv),n,i,sym(),change(t=>next(XX,YY,n,t,vv),x,u,eqLastX,change(t=>next(XX,YY,n,x,t),y,vv,ey,both('hyp','hyp'))));
const ext=gens([i,u,vv],intros(3,cases(next(XX,YY,i,u,vv),eq(i,n),last,prevStep)));
lemma('pell_pair_step',[a,d,n,x,y],[F(n,x,y)],F(s(n),f(x,y),g(x,y)),open(n,x,y,
 appendCode(ax,bx,s(n),f(x,y),cx,dx,appendCode(ay,by,s(n),g(x,y),cy,dy,witnesses([cx,dx,cy,dy],pack(copyX(0,1,posSucc(n)),copyY(0,0,posSucc(n)),ext,'hyp','hyp'))))));
lemma('pell_pair_total',[a,d],[],all(n,exists([x,y],F(n,x,y))),induct(n,witnesses([1,0],use('pell_pair_start',a,d)),
 obtainAll([x,y],F(n,x,y),'hyp',witnesses([f(x,y),g(x,y)],apply('pell_pair_step',[a,d,n,x,y])))));
const prefix=gens([i,u,vv],intros(3,at(s(n),i,u,vv,ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp','hyp')));
const earlier=(u,v)=>witnesses([ax,bx,ay,by],pack('hyp','hyp',prefix,'hyp','hyp'));
const end=at(s(n),n,U,V,refl(s(n)),'hyp','hyp'),eqX=sameEntry(ax,bx,s(n),z,f(U,V),'hyp',left(Y(s(n),g(U,V)),end)),eqY=sameEntry(ay,by,s(n),w,g(U,V),'hyp',right(X(s(n),f(U,V)),end));
const peelParts=(z,w,u,v)=>[F(n,u,v),eq(z,f(u,v)),eq(w,g(u,v))];
lemma('pell_pair_peel',[a,d,n,z,w],[F(s(n),z,w)],exists([U,V],conj(...peelParts(z,w,U,V))),open(s(n),z,w,obtain(U,X(n,U),readEntry(ax,bx,n),obtain(V,Y(n,V),readEntry(ay,by,n),witnesses([U,V],pack(earlier(U,V),eqX,eqY))))));
const peel=(z,w,u,v,body)=>obtainAll([u,v],conj(...peelParts(z,w,u,v)),apply('pell_pair_peel',[a,d,n,z,w]),unpack(peelParts(z,w,u,v),'hyp',body));
const single=n=>{const [X,Y,Z,W]=vars('X Y Z W');return every([X,Y,Z,W],impl(F(n,X,Y),F(n,Z,W),and(eq(X,Z),eq(Y,W))))};
const atZero=(x,y)=>apply('pell_pair_zero',[a,d,x,y]);
const initUniq=both(via(1,left(eq(y,0),atZero(x,y)),sym(left(eq(w,0),atZero(z,w)))),via(0,right(eq(x,1),atZero(x,y)),sym(right(eq(z,1),atZero(z,w)))));
const [aa,bb,cc,dd]=vars('aa bb cc dd');const IH=invoke([aa,bb,cc,dd],[F(n,aa,bb),F(n,cc,dd)],and(eq(aa,cc),eq(bb,dd)),[U,V,P,Q],['hyp','hyp'],'hyp');
const sameF=via(f(U,V),'hyp',f(P,Q),rw(U,P,left(eq(V,Q),IH),rw(V,Q,right(eq(U,P),IH))),sym()),sameG=via(g(U,V),'hyp',g(P,Q),rw(U,P,left(eq(V,Q),IH),rw(V,Q,right(eq(U,P),IH))),sym());
lemma('pell_pair_unique',[a,d],[],all(n,single(n)),induct(n,gens([x,y,z,w],intros(2,initUniq)),gens([x,y,z,w],intros(2,peel(x,y,U,V,peel(z,w,P,Q,both(sameF,sameG)))))));
const prevEq=invoke([aa,bb,cc,dd],[F(n,aa,bb),F(n,cc,dd)],and(eq(aa,cc),eq(bb,dd)),[U,V,x,y],['hyp','hyp'],use('pell_pair_unique',a,d,n));
const atEqF=via(f(U,V),'hyp',rw(U,x,left(eq(V,y),prevEq),rw(V,y,right(eq(U,x),prevEq)))),atEqG=via(g(U,V),'hyp',rw(U,x,left(eq(V,y),prevEq),rw(V,y,right(eq(U,x),prevEq))));
lemma('pell_pair_at_succ',[a,d,n,x,y,z,w],[F(n,x,y),F(s(n),z,w)],and(eq(z,f(x,y)),eq(w,g(x,y))),peel(z,w,U,V,both(atEqF,atEqG)));

const sq=t=>mul(t,t), inv=(x,y)=>eq(sq(x),add(mul(d,sq(y)),1)),param=eq(sq(a),add(d,1));
const cross=mul(2,mul(mul(mul(a,d),x),y));
const expandedL=add(add(mul(sq(a),sq(x)),cross),mul(sq(d),sq(y)));
const expandedR=add(add(add(mul(d,sq(x)),cross),mul(mul(d,sq(a)),sq(y))),1);
lemma('pell_pair_norm_step',[a,d,x,y],[param,inv(x,y)],inv(f(x,y),g(x,y)),via(expandedL,'ring',expandedR,rw(sq(a),add(d,1),'hyp',rw(sq(x),add(mul(d,sq(y)),1),'hyp')),'ring'));
const invar=n=>{const [X,Y]=vars('ix iy');return every([X,Y],imp(F(n,X,Y),inv(X,Y)))};
const initH=apply('pell_pair_zero',[a,d,x,y]);
const initInv=rw(x,1,left(eq(y,0),initH),rw(y,0,right(eq(x,1),initH)));
const [xx,yy]=vars('xx yy');const ih=invoke([xx,yy],[F(n,xx,yy)],inv(xx,yy),[U,V],['hyp'],'hyp');
const stepInv=rw(z,f(U,V),'hyp',rw(w,g(U,V),'hyp',apply('pell_pair_norm_step',[a,d,U,V],['hyp',ih])));
lemma('pell_pair_norm_invariant',[a,d],[param],all(n,invar(n)),induct(n,gens([x,y],intro(initInv)),gens([z,w],intro(peel(z,w,U,V,stepInv)))));
const m=v('m');const eqProdX=(x,y,u,v)=>add(mul(x,u),mul(mul(d,y),v));const eqProdY=(x,y,u,v)=>add(mul(x,v),mul(y,u));
const eqAdd=(x,y,u,v,z,w)=>and(eq(z,eqProdX(x,y,u,v)),eq(w,eqProdY(x,y,u,v)));
const atAdd=n=>{const [u,v,z,w]=vars('u v z w');return every([u,v,z,w],impl(F(n,u,v),F(add(m,n),z,w),eqAdd(x,y,u,v,z,w)))};
const [u0,v0]=vars('u0 v0');const hZero=apply('pell_pair_zero',[a,d,u0,v0]);
const source0=change(t=>F(t,z,w),add(m,0),m,'ring','hyp');
const hSame=invoke([aa,bb,cc,dd],[F(m,aa,bb),F(m,cc,dd)],and(eq(aa,cc),eq(bb,dd)),[z,w,x,y],[source0,'hyp'],use('pell_pair_unique',a,d,m));
const initial=both(rw(u0,1,left(eq(v0,0),hZero),rw(v0,0,right(eq(u0,1),hZero),via(x,left(eq(w,y),hSame),'ring'))),rw(u0,1,left(eq(v0,0),hZero),rw(v0,0,right(eq(u0,1),hZero),via(y,right(eq(z,x),hSame),'ring'))));
const peelAt=(n,z,w,u,v,body,proof='hyp')=>{const ps=[F(n,u,v),eq(z,f(u,v)),eq(w,g(u,v))];return obtainAll([u,v],conj(...ps),apply('pell_pair_peel',[a,d,n,z,w],[proof]),unpack(ps,'hyp',body))};
const [ii,jj,kk,ll]=vars('ii jj kk ll');const hypotheses=invoke([ii,jj,kk,ll],[F(n,ii,jj),F(add(m,n),kk,ll)],eqAdd(x,y,ii,jj,kk,ll),[U,V,P,Q],['hyp','hyp'],'hyp');
const first=rw(z,f(P,Q),'hyp',rw(P,eqProdX(x,y,U,V),left(eq(Q,eqProdY(x,y,U,V)),hypotheses),rw(Q,eqProdY(x,y,U,V),right(eq(P,eqProdX(x,y,U,V)),hypotheses),rw(u0,f(U,V),'hyp',rw(v0,g(U,V),'hyp')))));
const second=rw(w,g(P,Q),'hyp',rw(P,eqProdX(x,y,U,V),left(eq(Q,eqProdY(x,y,U,V)),hypotheses),rw(Q,eqProdY(x,y,U,V),right(eq(P,eqProdX(x,y,U,V)),hypotheses),rw(u0,f(U,V),'hyp',rw(v0,g(U,V),'hyp')))));
const shift=change(t=>F(t,z,w),add(m,s(n)),s(add(m,n)),'ring','hyp');
const step=peelAt(n,u0,v0,U,V,peelAt(add(m,n),z,w,P,Q,both(first,second),shift));
lemma('pell_pair_add',[a,d,m,x,y],[F(m,x,y)],all(n,atAdd(n)),induct(n,gens([u0,v0,z,w],intros(2,initial)),gens([u0,v0,z,w],intros(2,step))));

const k=v('k'),uu=v('uu'),vv2=v('vv2');const result=(x,y,u,v,z,w)=>and(eq(add(x,mul(mul(d,w),v)),mul(z,u)),eq(add(y,mul(z,v)),mul(u,w)));
const [N1,A1,B1,C1,D1]=vars('N1 A1 B1 C1 D1');
const Hsum=change(t=>F(t,z,w),m,add(k,n),sym(),'hyp');
const sumEq=invoke([N1,A1,B1,C1,D1],[F(N1,A1,B1),F(add(k,N1),C1,D1)],eqAdd(x,y,A1,B1,C1,D1),[n,uu,vv2,z,w],['hyp',Hsum],apply('pell_pair_add',[a,d,k,x,y]));
const [NI,XI,YI]=vars('NI XI YI');const Hnorm=invoke([NI,XI,YI],[F(NI,XI,YI)],inv(XI,YI),[n,uu,vv2],['hyp'],apply('pell_pair_norm_invariant',[a,d],['hyp']));
const L1=add(add(x,mul(mul(mul(d,x),vv2),vv2)),mul(mul(mul(d,y),uu),vv2));
const R1=add(mul(x,mul(uu,uu)),mul(mul(mul(d,y),vv2),uu));
const L2=add(add(y,mul(mul(x,uu),vv2)),mul(mul(mul(d,y),vv2),vv2));
const R2=add(mul(mul(x,vv2),uu),mul(y,mul(uu,uu)));
const eq1=rw(z,eqProdX(x,y,uu,vv2),left(eq(w,eqProdY(x,y,uu,vv2)),sumEq),rw(w,eqProdY(x,y,uu,vv2),right(eq(z,eqProdX(x,y,uu,vv2)),sumEq),via(L1,'ring',R1,rw(mul(uu,uu),add(mul(d,mul(vv2,vv2)),1),Hnorm),'ring')));
const eq2=rw(z,eqProdX(x,y,uu,vv2),left(eq(w,eqProdY(x,y,uu,vv2)),sumEq),rw(w,eqProdY(x,y,uu,vv2),right(eq(z,eqProdX(x,y,uu,vv2)),sumEq),via(L2,'ring',R2,rw(mul(uu,uu),add(mul(d,mul(vv2,vv2)),1),Hnorm),'ring')));
lemma('pell_pair_sub',[a,d,m,n,k,x,y,uu,vv2,z,w],[param,eq(add(k,n),m),F(k,x,y),F(n,uu,vv2),F(m,z,w)],result(x,y,uu,vv2,z,w),both(eq1,eq2));

const j0=v('j0'),kD=v('kD'),rD=v('rD'),uJ=v('uJ'),vJ=v('vJ'),zK=v('zK'),wK=v('wK'),P2=v('P2'),Q2=v('Q2'),rX=v('rX'),rY=v('rY');
const MR=(a,b,c)=>Mod(a,b,c),twice=mul(2,n),four=mul(4,n);
const readPair=(k,u,v,body)=>{const [I,X,Y]=vars('I X Y');return obtainAll([u,v],F(k,u,v),spec(I,exists([X,Y],F(I,X,Y)),k,use('pell_pair_total',a,d)),body)};
const addAt=(m,n,x,y,u,v,z,w,p='hyp',q='hyp',r='hyp')=>{const [N,U,V,Z,W]=vars('N U V Z W');return invoke([N,U,V,Z,W],[F(N,U,V),F(add(m,N),Z,W)],eqAdd(x,y,U,V,Z,W),[n,u,v,z,w],[q,r],apply('pell_pair_add',[a,d,m,x,y],[p]))};
const invAt=(k,x,y,p='hyp')=>{const [K,X,Y]=vars('K X Y');return invoke([K,X,Y],[F(K,X,Y)],inv(X,Y),[k,x,y],[p],apply('pell_pair_norm_invariant',[a,d],['hyp']))};
const HXnorm=invAt(n,x,y);
const lemExpr=add(mul(mul(d,y),mul(y,uJ)),uJ);
const lemP=witness(mul(x,uJ),via(mul(mul(x,x),uJ),'ring',rw(mul(x,x),add(mul(d,mul(y,y)),1),HXnorm)));
lemma('pell_x_period_dvd_lem',[a,d,n,j0,x,y,uJ,vJ],[param,F(n,x,y),F(j0,uJ,vJ)],dvd(x,lemExpr),lemP);
const Fdouble=change(t=>F(t,P2,Q2),twice,add(n,n),'ring','hyp');
const Hdouble=addAt(n,n,x,y,x,y,P2,Q2,'hyp','hyp',Fdouble);
const dblX=witness(mul(2,x),via(add(mul(x,x),mul(x,x)),'ring',add(eqProdX(x,y,x,y),1),rw(mul(x,x),add(mul(d,mul(y,y)),1),HXnorm),rw(eqProdX(x,y,x,y),P2,sym(left(eq(Q2,eqProdY(x,y,x,y)),Hdouble)))));
const dblY=witness(mul(2,y),via(eqProdY(x,y,x,y),'ring',sym(right(eq(P2,eqProdX(x,y,x,y)),Hdouble))));
lemma('pell_x_period_double',[a,d,n,x,y,P2,Q2],[param,F(n,x,y),F(twice,P2,Q2)],and(dvd(x,add(P2,1)),dvd(x,Q2)),both(dblX,dblY));
const Hdd=apply('pell_x_period_double',[a,d,n,x,y,P2,Q2]);
const dP=apply('rp_dvd_mul',[x,add(P2,1),uJ],[left(dvd(x,Q2),Hdd)]);
const dQ=apply('rp_dvd_mul',[x,Q2,mul(d,vJ)],[right(dvd(x,add(P2,1)),Hdd)]);
const dSum=apply('dvd_add',[x,mul(add(P2,1),uJ),mul(Q2,mul(d,vJ))],[dP,dQ]);
const HXsum=addAt(twice,j0,P2,Q2,uJ,vJ,zK,wK);
const addEquality=via(add(eqProdX(P2,Q2,uJ,vJ),uJ),'ring',rw(eqProdX(P2,Q2,uJ,vJ),zK,sym(left(eq(wK,eqProdY(P2,Q2,uJ,vJ)),HXsum))));
const addDvd=change(t=>dvd(x,t),add(mul(add(P2,1),uJ),mul(Q2,mul(d,vJ))),add(zK,uJ),addEquality,dSum);
lemma('pell_x_period_2add',[a,d,n,j0,x,y,uJ,vJ,zK,wK],[param,F(n,x,y),F(j0,uJ,vJ),F(add(twice,j0),zK,wK)],MR(x,add(zK,uJ),0),readPair(twice,P2,Q2,apply('dvd_mod_eq_zero_nat',[x,add(zK,uJ)],[addDvd])));
const Hsub=apply('pell_pair_sub',[a,d,twice,j0,kD,zK,wK,uJ,vJ,P2,Q2]);
const Pplus=change(t=>dvd(x,t),mul(add(P2,1),uJ),add(mul(P2,uJ),uJ),'ring',dP);
const Qterm=change(t=>dvd(x,t),mul(Q2,mul(d,vJ)),mul(mul(d,Q2),vJ),'ring',dQ);
const subSum=change(t=>dvd(x,t),add(mul(P2,uJ),uJ),add(mul(mul(d,Q2),vJ),add(zK,uJ)),via(add(add(zK,mul(mul(d,Q2),vJ)),uJ),rw(mul(P2,uJ),add(zK,mul(mul(d,Q2),vJ)),sym(left(eq(add(wK,mul(P2,vJ)),mul(uJ,Q2)),Hsub))),'ring'),Pplus);
const subDvd=apply('dvd_remove_left',[x,mul(mul(d,Q2),vJ),add(zK,uJ)],[Qterm,subSum]);
lemma('pell_x_period_2sub',[a,d,n,j0,kD,x,y,uJ,vJ,zK,wK],[param,eq(add(kD,j0),twice),F(n,x,y),F(j0,uJ,vJ),F(kD,zK,wK)],MR(x,add(zK,uJ),0),readPair(twice,P2,Q2,apply('dvd_mod_eq_zero_nat',[x,add(zK,uJ)],[subDvd])));
const add1=apply('pell_x_period_2add',[a,d,n,j0,x,y,uJ,vJ,rX,rY]);
const Ffour=change(t=>F(t,zK,wK),add(four,j0),add(twice,add(twice,j0)),'ring','hyp');
const add2=apply('pell_x_period_2add',[a,d,n,add(twice,j0),x,y,rX,rY,zK,wK],['hyp','hyp','hyp',Ffour]);
const cancelM=(p,q,r,h1,h2)=>apply('nat_mod_eq_add_right_cancel_prime',[x,p,q,r],[mtrans(x,add(p,r),0,add(q,r),h2,msym(x,add(q,r),0,changeM(x,add(q,r),0,add(r,q),0,h1)))]);
lemma('pell_x_period_4add',[a,d,n,j0,x,y,uJ,vJ,zK,wK],[param,F(n,x,y),F(j0,uJ,vJ),F(add(four,j0),zK,wK)],MR(x,zK,uJ),readPair(add(twice,j0),rX,rY,cancelM(zK,uJ,rX,add1,add2)));
const sub1=apply('pell_x_period_2sub',[a,d,n,j0,rD,x,y,uJ,vJ,rX,rY]);
const kEq=mp(eq(add(kD,j0),add(add(twice,rD),j0)),use('add_right_cancel',kD,add(twice,rD),j0),via(four,'hyp',add(twice,twice),'ring',add(twice,add(rD,j0)),rw(twice,add(rD,j0),sym(),'ring'),'ring'));
const FsumK=change(t=>F(t,zK,wK),kD,add(twice,rD),kEq,'hyp');
const sub2=apply('pell_x_period_2add',[a,d,n,rD,x,y,rX,rY,zK,wK],['hyp','hyp','hyp',FsumK]);
lemma('pell_x_period_4sub',[a,d,n,j0,kD,rD,x,y,uJ,vJ,zK,wK],[param,eq(add(kD,j0),four),eq(add(rD,j0),twice),F(n,x,y),F(j0,uJ,vJ),F(kD,zK,wK)],MR(x,zK,uJ),readPair(rD,rX,rY,cancelM(zK,uJ,rX,sub1,sub2)));
const a1=lt(1,a),positive=lt(0,a),xp=x=>lt(0,x),yp=y=>le(0,y);
const xPosAt=n=>{const [X,Y]=vars('X Y');return every([X,Y],imp(F(n,X,Y),xp(X)))};
const zH=apply('pell_pair_zero',[a,d,x,y]);
const basePos=change(t=>xp(t),1,x,sym(left(eq(y,0),zH)),posSucc(0));
const [oxx,oyy,zz,ww]=vars('oxx oyy zz ww');const IHPos=invoke([oxx,oyy],[F(n,oxx,oyy)],xp(oxx),[U,V],['hyp'],'hyp');
const mulPos=posMul(U,a,IHPos,ltLe(0,1,a,posSucc(0),weaken(1,a,'hyp')));
const stepPos=change(t=>xp(t),f(U,V),z,sym(),ltLe(0,mul(U,a),f(U,V),mulPos,convert(mul(U,a),f(U,V),add(mul(U,a),0),f(U,V),plus(mul(U,a),mul(U,a),0,mul(d,V),refl(mul(U,a)),zero(mul(d,V))))));
lemma('pell_x_positive',[a,d],[a1],all(n,xPosAt(n)),induct(n,gens([x,y],intro(basePos)),gens([z,w],intro(peel(z,w,U,V,stepPos)))));
const getPos=(n,x,y,h='hyp')=>{const K=v('K');return invoke([oxx,oyy],[F(n,oxx,oyy)],xp(oxx),[x,y],[h],spec(K,xPosAt(K),n,apply('pell_x_positive',[a,d],['hyp'])))};
const lx=lt(x,f(x,y)),ly=lt(y,g(x,y)),x1=getPos(n,x,y);
const Xbound=trans(s(x),add(x,x),f(x,y),convert(s(x),add(x,x),add(x,1),add(x,x),plus(x,x,1,x,refl(x),x1)),trans(add(x,x),mul(x,a),f(x,y),convert(add(x,x),mul(x,a),mul(x,2),mul(x,a),times(x,x,2,a,refl(x),'hyp')),convert(mul(x,a),f(x,y),add(mul(x,a),0),f(x,y),plus(mul(x,a),mul(x,a),0,mul(d,y),refl(mul(x,a)),zero(mul(d,y))))));
const Ybound=convert(s(y),g(x,y),add(1,y),g(x,y),plus(1,x,y,mul(y,a),x1,convert(y,mul(y,a),mul(y,1),mul(y,a),times(y,y,1,a,refl(y),weaken(1,a,'hyp')))));
lemma('pell_pair_order_step',[a,d,n,x,y],[a1,F(n,x,y)],and(lx,ly),both(Xbound,Ybound));
const xBound=n=>{const [X,Y]=vars('X Y');return every([X,Y],imp(F(n,X,Y),lt(n,X)))};
const yBound=n=>{const [X,Y]=vars('X Y');return every([X,Y],imp(F(n,X,Y),le(n,Y)))};
const IHX=invoke([oxx,oyy],[F(n,oxx,oyy)],lt(n,oxx),[U,V],['hyp'],'hyp'),IHY=invoke([oxx,oyy],[F(n,oxx,oyy)],le(n,oyy),[U,V],['hyp'],'hyp');
const stepOrder=apply('pell_pair_order_step',[a,d,n,U,V]);
const nx=change(t=>lt(s(n),t),f(U,V),z,sym(),trans(s(s(n)),s(U),f(U,V),succLe(s(n),U,IHX),left(lt(V,g(U,V)),stepOrder)));
const ny=change(t=>le(s(n),t),g(U,V),w,sym(),trans(s(n),s(V),g(U,V),succLe(n,V,IHY),right(lt(U,f(U,V)),stepOrder)));
lemma('pell_x_gt_n',[a,d],[a1],all(n,xBound(n)),induct(n,gens([x,y],intro(getPos(0,x,y))),gens([z,w],intro(peel(z,w,U,V,nx)))));
lemma('pell_y_ge_n',[a,d],[a1],all(n,yBound(n)),induct(n,gens([x,y],intro(zero(y))),gens([z,w],intro(peel(z,w,U,V,ny)))));
const monoAt=n=>{const [m,x,y,z,w]=vars('m x y z w');return every([m,x,y,z,w],impl(lt(m,n),F(m,x,y),F(n,z,w),and(lt(x,z),lt(y,w))))};
const meq=eq(m,n),sameProof=change(t=>F(t,x,y),m,n,'hyp','hyp'),same=invoke([aa,bb,cc,dd],[F(n,aa,bb),F(n,cc,dd)],and(eq(aa,cc),eq(bb,dd)),[x,y,U,V],[sameProof,'hyp'],use('pell_pair_unique',a,d,n));
const directX=change(t=>lt(t,z),U,x,sym(left(eq(y,V),same)),change(t=>lt(U,t),f(U,V),z,sym(),left(lt(V,g(U,V)),stepOrder))),directY=change(t=>lt(t,w),V,y,sym(right(eq(x,U),same)),change(t=>lt(V,t),g(U,V),w,sym(),right(lt(U,f(U,V)),stepOrder)));
const [mm,Ax,Ay,Bx,By]=vars('mm Ax Ay Bx By');const Mlt=strict(m,n,unsucc(m,n,'hyp'),'hyp');const monoIH=invoke([mm,Ax,Ay,Bx,By],[lt(mm,n),F(mm,Ax,Ay),F(n,Bx,By)],and(lt(Ax,Bx),lt(Ay,By)),[m,x,y,U,V],[Mlt,'hyp','hyp'],'hyp');
const priorX=change(t=>lt(x,t),f(U,V),z,sym(),ltLe(x,U,f(U,V),left(lt(y,V),monoIH),weaken(U,f(U,V),left(lt(V,g(U,V)),stepOrder)))),priorY=change(t=>lt(y,t),g(U,V),w,sym(),ltLe(y,V,g(U,V),right(lt(x,U),monoIH),weaken(V,g(U,V),right(lt(U,f(U,V)),stepOrder))));
const monoStep=gens([m,x,y,z,w],intros(3,peel(z,w,U,V,cases(and(lt(x,z),lt(y,w)),meq,both(directX,directY),both(priorX,priorY)))));
lemma('pell_pair_monotone',[a,d],[a1],all(n,monoAt(n)),induct(n,gens([m,x,y,z,w],intros(3,absurd(conflict(m,0,'hyp',zero(m))))),monoStep));

const jBasic=v('jBasic'),i0=v('i0'),xm=v('xm'),ym=v('ym'),ri=v('ri'),rj=v('rj');
const monoAt2=(m,n,x,y,z,w,p='hyp',q='hyp',h='hyp')=>{const [N,M,X,Y,Z,W]=vars('N M X Y Z W');return invoke([N,M,X,Y,Z,W],[lt(M,N),F(M,X,Y),F(N,Z,W)],and(lt(X,Z),lt(Y,W)),[n,m,x,y,z,w],[h,p,q],apply('pell_pair_monotone',[a,d],['hyp']))};
const xlt=left(lt(y,w),monoAt2(i0,jBasic,x,y,z,w));const zlt=left(lt(w,ym),monoAt2(jBasic,n,z,w,xm,ym));const xiLt=ltLe(x,z,xm,xlt,weaken(z,xm,zlt));
const remEq=(a,m,r,h)=>{const K=v('K');return invoke([K],[Rem(a,m,K)],eq(K,a),[r],['hyp'],apply('nat_mod_eq_of_mod_eq',[a,a,m],[use('nat_mod_eq_refl',m,a),h]))};
const riEq=remEq(x,xm,ri,xiLt),rjEq=remEq(z,xm,rj,zlt);
const resLt=change(t=>lt(t,rj),x,ri,sym(riEq),change(t=>lt(x,t),z,rj,sym(rjEq),xlt));
lemma('pell_residue_mono_small',[a,d,i0,jBasic,n,x,y,z,w,xm,ym,ri,rj],[a1,lt(i0,jBasic),lt(jBasic,n),F(i0,x,y),F(jBasic,z,w),F(n,xm,ym),Rem(x,xm,ri),Rem(z,xm,rj)],lt(ri,rj),resLt);
const twoGe=trans(2,4,mul(a,a),witness(2),convert(4,mul(a,a),mul(2,2),mul(a,a),times(2,a,2,a,'hyp','hyp')));const dPos=cancel(1,d,1,convert(add(1,1),add(d,1),2,mul(a,a),twoGe,'ring','hyp'));
const hNext=apply('pell_pair_at_succ',[a,d,n,x,y,z,w]);const zEq=left(eq(w,g(x,y)),hNext);
const limit=eq(mul(2,x),z);
const yGeAt=(n,x,y)=>{const [K,X,Y]=vars('K X Y');return invoke([K,X,Y],[F(K,X,Y)],le(K,Y),[n,x,y],['hyp'],apply('pell_y_ge_n',[a,d],['hyp']))};
const yPos=ltLe(0,n,y,pos(n,'hyp'),yGeAt(n,x,y));const mulPos2=posMul(d,y,dPos,yPos);
const lower=convert(mul(2,x),mul(x,a),mul(2,x),mul(a,x),times(2,a,x,x,'hyp',refl(x)));
const bigger=convert(s(mul(x,a)),f(x,y),add(mul(x,a),1),f(x,y),plus(mul(x,a),mul(x,a),1,mul(d,y),refl(mul(x,a)),mulPos2));
const bad=absurd(conflict(mul(2,x),z,change(t=>lt(mul(2,x),t),f(x,y),z,sym(zEq),leLt(mul(2,x),mul(x,a),f(x,y),lower,bigger)),fromEq(z,mul(2,x),sym())));
const nzeroF=change(t=>F(t,x,y),n,0,'hyp','hyp'),H0=apply('pell_pair_zero',[a,d,x,y],[nzeroF]);
const baseEq=via(f(x,y),rw(x,1,left(eq(y,0),H0),rw(y,0,right(eq(x,1),H0))),z,sym(zEq),mul(2,x),sym(),rw(x,1,left(eq(y,0),H0)));
lemma('pell_eq_double_next',[a,d,n,x,y,z,w],[a1,param,F(n,x,y),F(s(n),z,w),limit],and(eq(a,2),eq(n,0)),cases(and(eq(a,2),eq(n,0)),eq(n,0),both(baseEq,'hyp'),bad));

const kR=v('kR'),tR=v('tR'),nX=v('nX'),nY=v('nY'),kX=v('kX'),kY=v('kY'),tX=v('tX'),tY=v('tY'),rr=v('rr');
const reflectProof=cancelLt(tR,n,kR,change(t=>lt(t,add(n,kR)),add(n,n),add(tR,kR),via(mul(2,n),'ring',sym()),change(t=>lt(add(n,n),t),add(kR,n),add(n,kR),'ring',plusLt(n,kR,n,n,'hyp',refl(n)))));
lemma('pell_reflected_index_lt',[n,kR,tR],[lt(n,kR),eq(add(tR,kR),mul(2,n))],lt(tR,n),reflectProof);
const reflLt=apply('pell_reflected_index_lt',[n,kR,tR]);
const tMono=left(lt(tY,nY),monoAt2(tR,n,tX,tY,nX,nY,'hyp','hyp',reflLt));
const tPos=getPos(tR,tX,tY);
const gapR=v('gapR');
const highPeriod=apply('pell_x_period_2sub',[a,d,n,tR,kR,nX,nY,tX,tY,kX,kY],['hyp',via(add(tR,kR),'ring','hyp'),'hyp','hyp','hyp']);
const gapMod=change(t=>MR(nX,t,0),nX,add(gapR,tX),via(add(tX,gapR),sym(),'ring'),use('nat_modulus_mod_eq_zero',nX));
const highBridge=apply('nat_mod_eq_add_right_cancel_prime',[nX,kX,gapR,tX],[mtrans(nX,add(kX,tX),0,add(gapR,tX),highPeriod,msym(nX,add(gapR,tX),0,gapMod))]);
const gapLt=change(t=>lt(t,nX),add(0,gapR),gapR,'ring',change(t=>lt(add(0,gapR),t),add(tX,gapR),nX,'hyp',plusLt(0,tX,gapR,gapR,tPos,refl(gapR))));
const [rr0]=vars('rr0');const remHigh=invoke([rr0],[Rem(kX,nX,rr0)],eq(rr0,gapR),[rr],['hyp'],apply('nat_mod_eq_of_mod_eq',[kX,gapR,nX],[highBridge,gapLt]));
const highResult=rw(rr,gapR,remHigh,via(add(tX,gapR),'ring','hyp'));
lemma('pell_residue_high',[a,d,n,kR,tR,nX,nY,kX,kY,tX,tY,rr],[a1,param,lt(n,kR),eq(add(tR,kR),mul(2,n)),F(n,nX,nY),F(kR,kX,kY),F(tR,tX,tY),Rem(kX,nX,rr)],eq(add(rr,tX),nX),gap(gapR,tX,nX,highResult,weaken(tX,nX,tMono)));
const eqLe=(m,n,x,y,z,w,h='hyp',p='hyp',q='hyp')=>{const [A,B,C,D]=vars('A B C D');const fm=change(t=>F(t,x,y),m,n,'hyp',p);const same=invoke([A,B,C,D],[F(n,A,B),F(n,C,D)],and(eq(A,C),eq(B,D)),[x,y,z,w],[fm,q],use('pell_pair_unique',a,d,n));return cases(le(x,z),eq(m,n),fromEq(x,z,left(eq(y,w),same)),weaken(x,z,left(lt(y,w),monoAt2(m,n,x,y,z,w,p,q,strict(m,n,h,'hyp')))));};
lemma('pell_x_index_le',[a,d,m,n,x,y,z,w],[a1,le(m,n),F(m,x,y),F(n,z,w)],le(x,z),eqLe(m,n,x,y,z,w));
const iR=v('iR'),jR=v('jR'),riR=v('riR'),rjR=v('rjR'),xiR=v('xiR'),yiR=v('yiR'),xjR=v('xjR'),yjR=v('yjR'),tjR=v('tjR'),tiR=v('tiR'),xtjR=v('xtjR'),ytjR=v('ytjR'),xtiR=v('xtiR'),ytiR=v('ytiR'),pR=v('pR'),xpR=v('xpR'),ypR=v('ypR');
const ntriv=neg(conj(eq(a,2),eq(n,1),eq(iR,0),eq(jR,2)));
const jHigh= strict(n,jR,notLt(jR,n,'hyp'),intro(mp(eq(jR,n),'hyp',sym())));
const ijHigh=apply('pell_reflected_index_lt',[n,jR,tjR],[jHigh,via(add(jR,tjR),'ring','hyp')]);
const tjGraph=F(tjR,xtjR,ytjR);
const highJ=apply('pell_residue_high',[a,d,n,jR,tjR,nX,nY,xjR,yjR,xtjR,ytjR,rjR],['hyp','hyp',jHigh,via(add(jR,tjR),'ring','hyp'),'hyp','hyp','hyp','hyp']);
const tjSmall=left(lt(ytjR,nY),monoAt2(tjR,n,xtjR,ytjR,nX,nY,'hyp','hyp',ijHigh));
const rjPos=pos(rjR,intro(conflict(xtjR,nX,tjSmall,fromEq(nX,xtjR,sym(via(add(rjR,xtjR),rw(rjR,0,'hyp'),highJ))))));
const [X1,Y1,Z1,W1]=vars('X1 Y1 Z1 W1');
const iToN=change(t=>F(t,xiR,yiR),iR,n,'hyp','hyp');
const equalIN=invoke([X1,Y1,Z1,W1],[F(n,X1,Y1),F(n,Z1,W1)],and(eq(X1,Z1),eq(Y1,W1)),[xiR,yiR,nX,nY],[iToN,'hyp'],use('pell_pair_unique',a,d,n));
const nPosX=getPos(n,nX,nY);const riModZero=change(t=>MR(nX,t,0),nX,xiR,sym(left(eq(yiR,nY),equalIN)),use('nat_modulus_mod_eq_zero',nX));
const riZero=invoke([rr0],[Rem(xiR,nX,rr0)],eq(rr0,0),[riR],['hyp'],apply('nat_mod_eq_of_mod_eq',[xiR,0,nX],[riModZero,nPosX]));
const iEqual=change(t=>lt(t,rjR),0,riR,sym(riZero),rjPos);
const iHigh=strict(n,iR,notLt(iR,n,'hyp'),intro(mp(eq(iR,n),'hyp',sym())));
const tiSmall=apply('pell_reflected_index_lt',[n,iR,tiR],[iHigh,via(add(iR,tiR),'ring','hyp')]);
const highI=apply('pell_residue_high',[a,d,n,iR,tiR,nX,nY,xiR,yiR,xtiR,ytiR,riR],['hyp','hyp',iHigh,via(add(iR,tiR),'ring','hyp'),'hyp','hyp','hyp','hyp']);
const tjLtTi=cancelLt(tjR,tiR,iR,change(t=>lt(add(tjR,iR),t),add(tjR,jR),add(tiR,iR),via(add(jR,tjR),'ring',mul(2,n),'hyp',add(iR,tiR),sym(),'ring'),change(t=>lt(t,add(tjR,jR)),add(iR,tjR),add(tjR,iR),'ring',change(t=>lt(add(iR,tjR),t),add(jR,tjR),add(tjR,jR),'ring',plusLt(iR,jR,tjR,tjR,'hyp',refl(tjR))))));
const tXlt=left(lt(ytjR,ytiR),monoAt2(tjR,tiR,xtjR,ytjR,xtiR,ytiR,'hyp','hyp',tjLtTi));
const riHighLt=cancelLt(riR,rjR,xtjR,change(t=>lt(add(riR,xtjR),t),add(riR,xtiR),add(rjR,xtjR),via(nX,highI,sym(highJ)),change(t=>lt(t,add(riR,xtiR)),add(xtjR,riR),add(riR,xtjR),'ring',change(t=>lt(add(xtjR,riR),t),add(xtiR,riR),add(riR,xtiR),'ring',plusLt(xtjR,xtiR,riR,riR,tXlt,refl(riR))))));
const iHighCase=gap(tiR,iR,mul(2,n),readPair(tiR,xtiR,ytiR,riHighLt),le_trans_i());
function le_trans_i(){return trans(iR,jR,mul(2,n),weaken(iR,jR,'hyp'),'hyp')}
const xiLtN=left(lt(yiR,nY),monoAt2(iR,n,xiR,yiR,nX,nY));const riLow=remEq(xiR,nX,riR,xiLtN);
const iLeP=unsucc(iR,pR,change(t=>lt(iR,t),n,s(pR),'hyp','hyp'));
const tjLeP=unsucc(tjR,pR,change(t=>lt(tjR,t),n,s(pR),'hyp',ijHigh));
const xiLe=apply('pell_x_index_le',[a,d,iR,pR,xiR,yiR,xpR,ypR],['hyp',iLeP,'hyp','hyp']),xtjLe=apply('pell_x_index_le',[a,d,tjR,pR,xtjR,ytjR,xpR,ypR],['hyp',tjLeP,'hyp','hyp']);
const FNstep=change(t=>F(t,nX,nY),n,s(pR),'hyp','hyp');
const nxStep=left(eq(nY,g(xpR,ypR)),apply('pell_pair_at_succ',[a,d,pR,xpR,ypR,nX,nY],['hyp',FNstep]));
const twoXpLe=change(t=>le(mul(2,xpR),t),f(xpR,ypR),nX,sym(nxStep),trans(mul(2,xpR),mul(xpR,a),f(xpR,ypR),convert(mul(2,xpR),mul(xpR,a),mul(2,xpR),mul(a,xpR),times(2,a,xpR,xpR,'hyp',refl(xpR))),convert(mul(xpR,a),f(xpR,ypR),add(mul(xpR,a),0),f(xpR,ypR),plus(mul(xpR,a),mul(xpR,a),0,mul(d,ypR),refl(mul(xpR,a)),zero(mul(d,ypR))))));
const exceptional=apply('pell_eq_double_next',[a,d,pR,xpR,ypR,nX,nY],['hyp','hyp','hyp',FNstep,'hyp']);
const pZero=right(eq(a,2),exceptional);const nOne=via(s(pR),'hyp',rw(pR,0,pZero));
const iZero=apply('rp_zero_equal',[iR],[change(t=>le(iR,t),pR,0,pZero,iLeP)]),tjZero=apply('rp_zero_equal',[tjR],[change(t=>le(tjR,t),pR,0,pZero,tjLeP)]);
const jTwo=via(add(jR,tjR),rw(tjR,0,tjZero),mul(2,n),'hyp',rw(n,1,nOne));
const notDouble=intro(mp(conj(eq(a,2),eq(n,1),eq(iR,0),eq(jR,2)),'hyp',pack(left(eq(pR,0),exceptional),nOne,iZero,jTwo)));
const doubleLt=strict(mul(2,xpR),nX,twoXpLe,notDouble);
const sumLe=convert(add(xiR,xtjR),mul(2,xpR),add(xiR,xtjR),add(xpR,xpR),plus(xiR,xpR,xtjR,xpR,xiLe,xtjLe));
const iLowLt=cancelLt(riR,rjR,xtjR,change(t=>lt(t,add(rjR,xtjR)),add(xiR,xtjR),add(riR,xtjR),rw(xiR,riR,sym(riLow)),change(t=>lt(add(xiR,xtjR),t),nX,add(rjR,xtjR),sym(highJ),leLt(add(xiR,xtjR),mul(2,xpR),nX,sumLe,doubleLt))));
const lowCrossCase=obtain(pR,eq(n,s(pR)),posPred(n,'hyp'),readPair(pR,xpR,ypR,iLowLt));
const highCase=gap(tjR,jR,mul(2,n),readPair(tjR,xtjR,ytjR,cases(lt(riR,rjR),lt(iR,n),lowCrossCase,cases(lt(riR,rjR),eq(iR,n),iEqual,iHighCase))), 'hyp');
const lowCase=apply('pell_residue_mono_small',[a,d,iR,jR,n,xiR,yiR,xjR,yjR,nX,nY,riR,rjR]);
lemma('pell_residue_mono_full',[a,d,iR,jR,n,xiR,yiR,xjR,yjR,nX,nY,riR,rjR],[a1,param,lt(0,n),lt(iR,jR),le(jR,mul(2,n)),neg(eq(jR,n)),ntriv,F(iR,xiR,yiR),F(jR,xjR,yjR),F(n,nX,nY),Rem(xiR,nX,riR),Rem(xjR,nX,rjR)],lt(riR,rjR),cases(lt(riR,rjR),lt(jR,n),lowCase,highCase));

const modij=MR(nX,xiR,xjR),exc=(i,j)=>conj(eq(a,2),eq(n,1),eq(i,0),eq(j,2)),noexc=(i,j)=>neg(exc(i,j));
const strictIJ=strict(iR,jR,'hyp','hyp');
const nzeroJ=change(t=>le(jR,t),mul(2,n),0,rw(n,0,'hyp'),'hyp');
const nzeroBad=absurd(conflict(iR,0,ltLe(iR,jR,0,strictIJ,nzeroJ),zero(iR)));
const nonzeroN=pos(n,'hyp');
const jnStrict=change(t=>lt(iR,t),jR,n,'hyp',strictIJ);
const jGraphN=change(t=>F(t,xjR,yjR),jR,n,'hyp','hyp');
const [ja,jb,jc,jd]=vars('ja jb jc jd');const jSame=invoke([ja,jb,jc,jd],[F(n,ja,jb),F(n,jc,jd)],and(eq(ja,jc),eq(jb,jd)),[xjR,yjR,nX,nY],[jGraphN,'hyp'],use('pell_pair_unique',a,d,n));
const xjEq=left(eq(yjR,nY),jSame);const x_i_lt_n=left(lt(yiR,nY),monoAt2(iR,n,xiR,yiR,nX,nY,'hyp','hyp',jnStrict));
const Mself=mtrans(nX,xiR,nX,0,change(t=>MR(nX,xiR,t),xjR,nX,xjEq,'hyp'),use('nat_modulus_mod_eq_zero',nX));
const xiEq0=apply('nat_mod_eq_eq_of_lt_of_lt',[nX,xiR,0],[Mself,x_i_lt_n,getPos(n,nX,nY)]);
const equalNBad=absurd(mp(eq(0,xiR),ne(0,xiR,getPos(iR,xiR,yiR)),sym(xiEq0)));
const monoResid=apply('pell_residue_mono_full',[a,d,iR,jR,n,xiR,yiR,xjR,yjR,nX,nY,riR,rjR],['hyp','hyp',nonzeroN,strictIJ,'hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp']);
const eqResid=residuesEqual(nX,xiR,xjR,riR,rjR,'hyp','hyp','hyp');
const diffResBad=readR(xiR,nX,riR,readR(xjR,nX,rjR,absurd(mp(eq(riR,rjR),ne(riR,rjR,monoResid),eqResid))));
const notEqIJ=cases(eq(iR,jR),eq(n,0),nzeroBad,cases(eq(iR,jR),eq(jR,n),equalNBad,diffResBad));
lemma('pell_residue_injective_le',[a,d,n,iR,jR,xiR,yiR,xjR,yjR,nX,nY],[a1,param,le(iR,jR),le(jR,mul(2,n)),modij,noexc(iR,jR),F(iR,xiR,yiR),F(jR,xjR,yjR),F(n,nX,nY)],eq(iR,jR),cases(eq(iR,jR),eq(iR,jR),'hyp',notEqIJ));
const guard=(i,j)=>impl(eq(a,2),eq(n,1),and(imp(eq(i,0),neg(eq(j,2))),imp(eq(i,2),neg(eq(j,0)))));
const guardNow=ap('hyp',[eq(a,2),'hyp'],[eq(n,1),'hyp']);
const badOrd=intro(unpack([eq(a,2),eq(n,1),eq(iR,0),eq(jR,2)],'hyp',mp(eq(jR,2),mp(eq(iR,0),left(imp(eq(iR,2),neg(eq(jR,0))),guardNow)), 'hyp')));
const badRev=intro(unpack([eq(a,2),eq(n,1),eq(jR,0),eq(iR,2)],'hyp',mp(eq(jR,0),mp(eq(iR,2),right(imp(eq(iR,0),neg(eq(jR,2))),guardNow)), 'hyp')));
const ord=apply('pell_residue_injective_le',[a,d,n,iR,jR,xiR,yiR,xjR,yjR,nX,nY],['hyp','hyp','hyp','hyp','hyp',badOrd,'hyp','hyp','hyp']);
const rev=sym(apply('pell_residue_injective_le',[a,d,n,jR,iR,xjR,yjR,xiR,yiR,nX,nY],['hyp','hyp',opposite(iR,jR),'hyp',msym(nX,xiR,xjR),badRev,'hyp','hyp','hyp']));
lemma('pell_residue_injective',[a,d,n,iR,jR,xiR,yiR,xjR,yjR,nX,nY],[a1,param,le(iR,mul(2,n)),le(jR,mul(2,n)),modij,guard(iR,jR),F(iR,xiR,yiR),F(jR,xjR,yjR),F(n,nX,nY)],eq(iR,jR),cases(eq(iR,jR),le(iR,jR),ord,rev));
// The guard's second branch is a simple contradiction from positive i and i=0.
const guardPos=intros(2,both(intros(2,conflict(1,2,refl(2),change(t=>le(2,t),n,1,'hyp',change(t=>le(t,n),iR,2,'hyp','hyp')))),intros(2,conflict(0,iR,'hyp',fromEq(iR,0,'hyp')))));
const i2n=trans(iR,n,mul(2,n),'hyp',convert(n,mul(2,n),mul(1,n),mul(2,n),times(1,2,n,n,use('le_succ',1),refl(n))));
const directI=apply('pell_residue_injective',[a,d,n,jR,iR,xjR,yjR,xiR,yiR,nX,nY],['hyp','hyp','hyp',i2n,'hyp',guardPos,'hyp','hyp','hyp']);
const jK=v('jK'),jKX=v('jKX'),jKY=v('jKY'),jRema=v('jRema');
// not le(j,2n) gives le(2n,j); a reflected index k therefore lies in [0,2n].
const kBound2=cancel(jK,mul(2,n),jR,convert(add(jK,jR),add(mul(2,n),jR),add(mul(2,n),mul(2,n)),add(mul(2,n),jR),plus(mul(2,n),mul(2,n),mul(2,n),jR,refl(mul(2,n)),opposite(jR,mul(2,n))),via(add(jR,jK),'ring',mul(4,n),'hyp','ring'),'ring'));
const reflected=apply('pell_x_period_4sub',[a,d,n,jK,jR,jRema,nX,nY,jKX,jKY,xjR,yjR],['hyp','hyp',via(add(jK,jRema),'ring','hyp'),'hyp','hyp','hyp']);
const reflectedMod=mtrans(nX,jKX,xjR,xiR,msym(nX,xjR,jKX,reflected),'hyp');
const reflectedEq=apply('pell_residue_injective',[a,d,n,jK,iR,jKX,jKY,xiR,yiR,nX,nY],['hyp','hyp',kBound2,i2n,reflectedMod,guardPos,'hyp','hyp','hyp']);
const rightAns=rw(iR,jK,sym(reflectedEq),'hyp');
const highAns=gap(jK,jR,mul(4,n),readPair(jK,jKX,jKY,gap(jRema,jK,mul(2,n),rightAns,kBound2)));
lemma('pell_residue_injective_four',[a,d,n,iR,jR,xiR,yiR,xjR,yjR,nX,nY],[a1,param,lt(0,iR),le(iR,n),le(jR,mul(4,n)),MR(nX,xjR,xiR),F(iR,xiR,yiR),F(jR,xjR,yjR),F(n,nX,nY)],either(eq(jR,iR),eq(add(jR,iR),mul(4,n))),intro(cases(eq(add(jR,iR),mul(4,n)),le(jR,mul(2,n)),absurd(mp(eq(jR,iR),'hyp',directI)),highAns)));

const [prBase,prX,prY,prQ,prZ,prW,prevX,prevY]=vars('prBase prX prY prQ prZ prW prevX prevY')
const pidx=q=>add(prBase,mul(mul(4,n),q));
const prGoal=q=>every([prZ,prW],imp(F(pidx(q),prZ,prW),MR(nX,prZ,prX)));
const prZero=change(t=>F(t,prZ,prW),pidx(0),prBase,'ring','hyp');
const prUniq=left(eq(prW,prY),invoke([ja,jb,jc,jd],[F(prBase,ja,jb),F(prBase,jc,jd)],and(eq(ja,jc),eq(jb,jd)),[prZ,prW,prX,prY],[prZero,'hyp'],use('pell_pair_unique',a,d,prBase)));
const prBaseProof=gens([prZ,prW],intro(sameMod(nX,prZ,prX,prUniq)));
const prNextGraph=change(t=>F(t,prZ,prW),pidx(s(prQ)),add(mul(4,n),pidx(prQ)),'ring','hyp');
const prPeriod=apply('pell_x_period_4add',[a,d,n,pidx(prQ),nX,nY,prevX,prevY,prZ,prW],['hyp','hyp','hyp',prNextGraph]);
const [iz,iw]=vars('iz iw');const prIH2=invoke([iz,iw],[F(pidx(prQ),iz,iw)],MR(nX,iz,prX),[prevX,prevY],['hyp'],'hyp');
const prStep=gens([prZ,prW],intro(readPair(pidx(prQ),prevX,prevY,mtrans(nX,prZ,prevX,prX,prPeriod,prIH2))));
lemma('pell_x_period_repetition',[a,d,n,prBase,nX,nY,prX,prY],[param,F(n,nX,nY),F(prBase,prX,prY)],all(prQ,prGoal(prQ)),induct(prQ,prBaseProof,prStep));
const [iq,ir,irX,irY]=vars('iq ir irX irY');
const cl_mm=mul(4,n),cl_c1=MR(cl_mm,jR,iR),cl_c2=MR(cl_mm,add(jR,iR),0);
const cl_jEq=via(add(mul(cl_mm,iq),ir),sym(),'ring');
const cl_jG=change(t=>F(t,xjR,yjR),jR,add(ir,mul(cl_mm,iq)),cl_jEq,'hyp');
const repeatAt=apply('pell_x_period_repetition',[a,d,n,ir,nX,nY,irX,irY],['hyp','hyp','hyp']);
// prGoal captures prBase and prX, so specialize via explicit invocation on the instantiated formula.
const cl_rr=spec(prQ,every([prZ,prW],imp(F(add(ir,mul(cl_mm,prQ)),prZ,prW),MR(nX,prZ,irX))),iq,repeatAt);
const modJr=invoke([prZ,prW],[F(add(ir,mul(cl_mm,iq)),prZ,prW)],MR(nX,prZ,irX),[xjR,yjR],[cl_jG],cl_rr);
const cl_remMod=mtrans(nX,irX,xjR,xiR,msym(nX,xjR,irX,modJr),'hyp');
const injBound=apply('pell_residue_injective_four',[a,d,n,iR,ir,xiR,yiR,irX,irY,nX,nY],['hyp','hyp','hyp','hyp',weaken(ir,cl_mm,'hyp'),cl_remMod,'hyp','hyp','hyp']);
const notEqualRem=intro(mp(cl_c1,'hyp',witnesses([0,iq],via(jR,'ring',add(mul(cl_mm,iq),ir),sym(),add(mul(cl_mm,iq),iR),rw(ir,iR,'hyp'),'ring'))));
const cl_refEq=mp(neg(eq(ir,iR)),injBound,notEqualRem);
const cl_second= witnesses([0,s(iq)],via(add(jR,iR),'ring',add(add(mul(cl_mm,iq),ir),iR),rw(jR,add(mul(cl_mm,iq),ir),sym()),add(mul(cl_mm,iq),add(ir,iR)),'ring',add(mul(cl_mm,iq),cl_mm),rw(add(ir,iR),cl_mm,cl_refEq),'ring'));
const cl_n4pos=posMul(4,n,posSucc(3),ltLe(0,iR,n,'hyp','hyp'));
const cl_arbitrary=obtainAll([iq,ir],Div(jR,cl_mm,iq,ir),apply('division_total',[jR,cl_mm],[cl_n4pos]),unpack([lt(ir,cl_mm),eq(add(mul(cl_mm,iq),ir),jR)],'hyp',readPair(ir,irX,irY,cl_second)));
lemma('pell_residue_index_classifier',[a,d,n,iR,jR,xiR,yiR,xjR,yjR,nX,nY],[a1,param,lt(0,iR),le(iR,n),MR(nX,xjR,xiR),F(iR,xiR,yiR),F(jR,xjR,yjR),F(n,nX,nY)],either(cl_c1,cl_c2),intro(cl_arbitrary));
const names=['pell_pair_total','pell_residue_index_classifier'];lemma('scope_pell_residue_classifier_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_residue_classifier_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
