import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,cells} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {coprime} from '../tools/graphs.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {division as Div} from '../tools/graphs.mjs'
import {pos,iff,forward,factor,dvdLE} from '../tools/divisibility.mjs'
import {modEq as MR,power,sub} from '../tools/graphs.mjs'
import {mtrans,msym,changeM,sameMod} from '../tools/modular.mjs'
import {subEq} from '../tools/truncated.mjs'
import {samePower} from '../tools/recursion.mjs'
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

const h=v('common_divisor');const uSq=mul(x,x),vSq=mul(d,mul(y,y));
const dxSq=apply('rp_dvd_mul',[h,x,x]);const dySq=apply('rp_dvd_mul',[h,y,y]);
const dY=change(t=>dvd(h,t),mul(mul(y,y),d),vSq,'ring',apply('rp_dvd_mul',[h,mul(y,y),d],[dySq]));
const dxSum=change(t=>dvd(h,t),uSq,add(vSq,1),'hyp',dxSq);
const dOne=apply('dvd_remove_left',[h,vSq,1],[dY,dxSum]);
lemma('pell_coprime_of_norm',[d,x,y],[inv(x,y)],coprime(x,y),gen(h,intros(2,apply('dvd_one',[h],[dOne]))));
// Specialize induction theorem to the actual recurrence index before applying graph hypothesis.
const k=v('k');const invAt=invoke([xx,yy],[F(n,xx,yy)],inv(xx,yy),[x,y],['hyp'],spec(k,invar(k),n,apply('pell_pair_norm_invariant',[a,d],['hyp'])));
lemma('pell_pair_coprime',[a,d],[param],all(n,every([x,y],imp(F(n,x,y),coprime(x,y)))),gen(n,gens([x,y],intro(apply('pell_coprime_of_norm',[d,x,y],[invAt])))));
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

const k0=v('k0'), q0=v('q0'), r0=v('r0');
const readPair=(k,u,v,body)=>{const [I,X,Y]=vars('I X Y');return obtainAll([u,v],F(k,u,v),spec(I,exists([X,Y],F(I,X,Y)),k,use('pell_pair_total',a,d)),body)};
const addAt=(m,n,x,y,u,v,z,w,p='hyp',q='hyp',r='hyp')=>{const [N,U,V,Z,W]=vars('N U V Z W');return invoke([N,U,V,Z,W],[F(N,U,V),F(add(m,N),Z,W)],eqAdd(x,y,U,V,Z,W),[n,u,v,z,w],[q,r],apply('pell_pair_add',[a,d,m,x,y],[p]))};
const yDvdAt=k=>{const [Z,W]=vars('Z W');return every([Z,W],imp(F(mul(m,k),Z,W),dvd(y,W)))};
const zeroMulF=change(t=>F(t,z,w),mul(m,0),0,'ring','hyp');
const zeroMulY=right(eq(z,1),apply('pell_pair_zero',[a,d,z,w],[zeroMulF]));
const zeroMulD=change(t=>dvd(y,t),0,w,sym(zeroMulY),use('divides_zero',y));
const [imx,imy]=vars('imx imy');const prevD=invoke([imx,imy],[F(mul(m,k0),imx,imy)],dvd(y,imy),[U,V],['hyp'],'hyp');
const nextF=change(t=>F(t,z,w),mul(m,s(k0)),add(mul(m,k0),m),'ring','hyp');
const addStep=addAt(mul(m,k0),m,U,V,x,y,z,w,'hyp','hyp',nextF);
const firstD=change(t=>dvd(y,t),mul(y,U),mul(U,y),'ring',apply('rp_dvd_mul',[y,y,U],[use('divides_self',y)]));
const secondD=apply('rp_dvd_mul',[y,V,x],[prevD]);
const nextD=change(t=>dvd(y,t),eqProdY(U,V,x,y),w,sym(right(eq(z,eqProdX(U,V,x,y)),addStep)),apply('dvd_add',[y,mul(U,y),mul(V,x)],[firstD,secondD]));
lemma('pell_y_mul_dvd',[a,d,m,x,y],[F(m,x,y)],all(k0,yDvdAt(k0)),induct(k0,gens([z,w],intro(zeroMulD)),gens([z,w],intro(readPair(mul(m,k0),U,V,nextD)))));
const ydAt=(m,k,x,y,z,w,p='hyp',q='hyp')=>{const [K,Z,W]=vars('K Z W');return invoke([K,Z,W],[F(mul(m,K),Z,W)],dvd(y,W),[k,z,w],[q],apply('pell_y_mul_dvd',[a,d,m,x,y],[p]))};
const copAt=(n,x,y,p='hyp')=>{const [N,X,Y]=vars('N X Y');return invoke([N,X,Y],[F(N,X,Y)],coprime(X,Y),[n,x,y],[p],apply('pell_pair_coprime',[a,d],['hyp']))};
const ygeAt=(n,x,y,p='hyp')=>{const [N,X,Y]=vars('N X Y');return invoke([N,X,Y],[F(N,X,Y)],le(N,Y),[n,x,y],[p],apply('pell_y_ge_n',[a,d],['hyp']))};
const monoAt2=(m,n,x,y,z,w,p='hyp',q='hyp')=>{const [N,M,X,Y,Z,W]=vars('N M X Y Z W');return invoke([N,M,X,Y,Z,W],[lt(M,N),F(M,X,Y),F(N,Z,W)],and(lt(X,Z),lt(Y,W)),[n,m,x,y,z,w],['hyp',p,q],apply('pell_pair_monotone',[a,d],['hyp']))};
const zeroM=change(t=>F(t,x,y),m,0,'hyp','hyp');
const HzeroY=right(eq(x,1),apply('pell_pair_zero',[a,d,x,y],[zeroM]));
const HzeroW=apply('dvd_zero_left',[w],[change(t=>dvd(t,w),y,0,HzeroY,'hyp')]);
const HzeroN=apply('rp_zero_equal',[n],[change(t=>le(n,t),w,0,HzeroW,ygeAt(n,z,w))]);
const zeroCase=change(t=>dvd(m,t),0,n,sym(HzeroN),use('divides_zero',m));
// The division equation is m*q+r=n; if r=0, rewrite its right-to-left expansion.
const found=witness(q0,via(add(mul(m,q0),r0),rw(r0,0,'hyp'),'hyp'));
const nSumF=change(t=>F(t,z,w),n,add(mul(m,q0),r0),sym(),'hyp');
const Ymult=ydAt(m,q0,x,y,U,V);const sumW=right(eq(z,eqProdX(U,V,P,Q)),addAt(mul(m,q0),r0,U,V,P,Q,z,w,'hyp','hyp',nSumF));
const YtimesP=apply('rp_dvd_mul',[y,V,P],[Ymult]);
const Ysum=change(t=>dvd(y,t),w,eqProdY(U,V,P,Q),sumW,'hyp');
const YuQ=apply('dvd_remove_left',[y,mul(V,P),mul(U,Q)],[YtimesP,change(t=>dvd(y,t),eqProdY(U,V,P,Q),add(mul(V,P),mul(U,Q)),'ring',Ysum)]);
const cUY=copAt(mul(m,q0),U,V);const cYU=apply('coprime_symm',[U,V],[cUY]);
const cY_U=apply('nat_coprime_of_dvd_left',[y,V,U],[Ymult,cYU]);
const YQ=forward(dvd(y,mul(U,Q)),dvd(y,Q),apply('nat_coprime_dvd_mul_left',[U,Q,y],[cY_U]),YuQ);
const Qpos=ltLe(0,r0,Q,pos(r0,'hyp'),ygeAt(r0,P,Q));
const Qne=intro(mp(eq(0,Q),ne(0,Q,Qpos),sym()));
const YleQ=apply('dvd_le',[y,Q],[YQ,Qne]);
const QltY=right(lt(P,x),monoAt2(r0,m,P,Q,x,y));
const badR=absurd(conflict(Q,y,QltY,YleQ));
const nonzeroR=readPair(mul(m,q0),U,V,readPair(r0,P,Q,badR));
const divided=obtainAll([q0,r0],Div(n,m,q0,r0),apply('division_total',[n,m],[pos(m,'hyp')]),unpack([lt(r0,m),eq(add(mul(m,q0),r0),n)],'hyp',cases(dvd(m,n),eq(r0,0),found,nonzeroR)));
const forwards=cases(dvd(m,n),eq(m,0),zeroCase,divided);
const back=factor(m,n,k0,ydAt(m,k0,x,y,z,w,'hyp',change(t=>F(t,z,w),n,mul(m,k0),sym(),'hyp')));
lemma('pell_y_dvd_iff',[a,d,m,n,x,y,z,w],[a1,param,F(m,x,y),F(n,z,w)],iff(dvd(y,w),dvd(m,n)),both(intro(forwards),intro(back)));
const km=v('km'),pm=v('pm'),jm=v('jm'),qm=v('qm'),pm1=v('pm1'),jm1=v('jm1'),qm1=v('qm1'),M2=mul(y,y),M3=mul(M2,y);
const Pow=(n,z)=>power(x,n,z),mref=(m,x)=>use('nat_mod_eq_refl',m,x),madd=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_add',[m,a,b,c,d],[p,q]),mr=(m,a,b,k,p)=>apply('nat_mod_eq_mul_right',[m,a,b,k],[p]),rhsY=(k,q)=>mul(mul(k,q),y),modGoal=(k,u,v,p,q)=>and(MR(M2,u,p),MR(M3,v,rhsY(k,q)));
const propAt=k=>{const [U,V,P,J,Q]=vars('U V P J Q');return every([U,V,P,J,Q],impl(F(mul(m,k),U,V),Pow(k,P),sub(k,1,J),Pow(J,Q),modGoal(k,U,V,P,Q)))};
const F0=change(t=>F(t,z,w),mul(m,0),0,'ring','hyp'),zeroH=apply('pell_pair_zero',[a,d,z,w],[F0]),xp0=left(eq(w,0),zeroH),yp0=right(eq(z,1),zeroH),pow0=apply('power_at_zero',[x,pm1]);
const baseX=sameMod(M2,z,pm1,via(1,xp0,sym(pow0))),baseY=sameMod(M3,w,rhsY(0,qm1),via(0,yp0,'ring'));
const readPow=(k,p,body)=>{const [I,P]=vars('I P');return obtain(p,Pow(k,p),spec(I,ex(P,Pow(I,P)),k,use('power_total',x)),body)};
const [UU,VV,PP,JJ,QQ]=vars('UU VV PP JJ QQ');const HMod=invoke([UU,VV,PP,JJ,QQ],[F(mul(m,km),UU,VV),Pow(km,PP),sub(km,1,JJ),Pow(JJ,QQ)],modGoal(km,UU,VV,PP,QQ),[U,V,pm,jm,qm],['hyp','hyp','hyp','hyp'],'hyp');
const xmod=left(MR(M3,V,rhsY(km,qm)),HMod),ymod=right(MR(M2,U,pm),HMod);
const nextPow=apply('power_at_succ',[x,km,pm,pm1]);
const j1Eq=mp(eq(add(1,jm1),add(1,km)),use('add_left_cancel',jm1,km,1),via(s(km),subEq(s(km),1,jm1,posSucc(km),'hyp'),'ring'));
const q1Eq=samePower(x,km,qm1,pm,change(t=>Pow(t,qm1),jm1,km,j1Eq,'hyp'),'hyp');
const j0Eq=subEq(km,1,jm,pos(km,'hyp'),'hyp');
const predPow=change(t=>Pow(t,mul(qm,x)),s(jm),km,via(add(1,jm),'ring',j0Eq),apply('power_step',[x,jm,qm]));
const q0MulEq=samePower(x,km,mul(qm,x),pm,predPow,'hyp');
const kqEq=cases(eq(mul(mul(km,qm),x),mul(km,pm)),eq(km,0),rw(km,0,'hyp'),via(mul(km,mul(qm,x)),'ring',rw(mul(qm,x),pm,q0MulEq)));
const nextFM=change(t=>F(t,z,w),mul(m,s(km)),add(mul(m,km),m),'ring','hyp');
const Hnext=addAt(mul(m,km),m,U,V,x,y,z,w,'hyp','hyp',nextFM);
const modV2=apply('nat_mod_eq_of_dvd',[M2,M3,V,rhsY(km,qm)],[witness(y,'rfl'),ymod]);
const VyMul=mr(M2,V,rhsY(km,qm),y,modV2);
const VyZero=apply('dvd_mod_eq_zero_nat',[M2,mul(rhsY(km,qm),y)],[witness(mul(km,qm),'ring')]);
const VyMod=mtrans(M2,mul(V,y),mul(rhsY(km,qm),y),0,VyMul,VyZero);
const dVy=apply('nat_mod_eq_mul_left',[M2,mul(V,y),0,d],[VyMod]);
const xTerm=mr(M2,U,pm,x,xmod);
const xSum=madd(M2,mul(U,x),mul(pm,x),mul(d,mul(V,y)),mul(d,0),xTerm,dVy);
const nextX=changeM(M2,z,pm1,add(mul(U,x),mul(d,mul(V,y))),add(mul(pm,x),mul(d,0)),xSum,via(eqProdX(U,V,x,y),'ring',sym(left(eq(w,eqProdY(U,V,x,y)),Hnext))),via(mul(pm,x),'ring',sym(nextPow)));
const UyTerm=apply('nat_mod_eq_mul_right_prime',[M2,U,pm,y],[xmod]);
const VxTerm=mr(M3,V,rhsY(km,qm),x,ymod);
const yTargetEq=via(mul(mul(mul(km,qm),x),y),'ring',rw(mul(mul(km,qm),x),mul(km,pm),kqEq));
const Vx=changeM(M3,mul(V,x),rhsY(km,pm),mul(V,x),mul(rhsY(km,qm),x),VxTerm,'rfl',yTargetEq);
const ySum=madd(M3,mul(U,y),mul(pm,y),mul(V,x),rhsY(km,pm),UyTerm,Vx);
const nextY=changeM(M3,w,rhsY(s(km),qm1),add(mul(U,y),mul(V,x)),add(mul(pm,y),rhsY(km,pm)),ySum,sym(right(eq(z,eqProdX(U,V,x,y)),Hnext)),rw(pm,qm1,sym(q1Eq)));
const multipleStep=readPair(mul(m,km),U,V,readPow(km,pm,obtain(jm,sub(km,1,jm),use('sub_total',km,1),readPow(jm,qm,both(nextX,nextY)))));
lemma('pell_multiple_mod',[a,d,m,x,y],[F(m,x,y)],all(km,propAt(km)),induct(km,gens([z,w,pm1,jm1,qm1],intros(4,both(baseX,baseY))),gens([z,w,pm1,jm1,qm1],intros(4,multipleStep))));
const xyModAt=(k,u,v,p,j,q)=>{const [K,U,V,P,J,Q]=vars('K U V P J Q');return invoke([K,U,V,P,J,Q],[F(mul(m,K),U,V),Pow(K,P),sub(K,1,J),Pow(J,Q)],modGoal(K,U,V,P,Q),[k,u,v,p,j,q],['hyp','hyp','hyp','hyp'],apply('pell_multiple_mod',[a,d,m,x,y]))};
const Y3=right(MR(M2,z,pm),xyModAt(y,z,w,pm,jm,qm));
const yAt2=apply('nat_mod_eq_of_dvd',[M2,M3,w,rhsY(y,qm)],[witness(y,'rfl'),Y3]);
const ySqZero=apply('dvd_mod_eq_zero_nat',[M2,rhsY(y,qm)],[witness(qm,'ring')]);
const ySqDiv=apply('mod_eq_zero_dvd',[M2,w],[mtrans(M2,w,rhsY(y,qm),0,yAt2,ySqZero)]);
lemma('pell_ysq_dvd',[a,d,m,x,y,z,w],[F(m,x,y),F(mul(m,y),z,w)],dvd(M2,w),readPow(y,pm,obtain(jm,sub(y,1,jm),use('sub_total',y,1),readPow(jm,qm,ySqDiv))));

const idxT=v('idxT'),pExp=v('pExp'),jExp=v('jExp'),qExp=v('qExp'),multK=v('multK');
const copPowAt=j=>{const Q=v('Q');return all(Q,impl(power(x,j,Q),dvd(y,mul(multK,Q)),dvd(y,multK)))};
const cancelBase=change(t=>dvd(y,t),mul(multK,pExp),multK,via(mul(multK,1),rw(pExp,1,apply('power_at_zero',[x,pExp])),'ring'),'hyp');
const cancelNext=apply('nat_coprime_dvd_mul_right',[mul(multK,qExp),x,y]);
const cancelHyp=forward(dvd(y,mul(mul(multK,qExp),x)),dvd(y,mul(multK,qExp)),cancelNext,change(t=>dvd(y,t),mul(multK,pExp),mul(mul(multK,qExp),x),via(mul(multK,mul(qExp,x)),rw(pExp,mul(qExp,x),'hyp'),'ring'),'hyp'));
const [pTmp]=vars('pTmp');const cancelIH=invoke([pTmp],[power(x,jExp,pTmp),dvd(y,mul(multK,pTmp))],dvd(y,multK),[qExp],['hyp',cancelHyp],'hyp');
lemma('pell_cancel_coprime_power',[x,y,multK],[coprime(y,x)],all(jExp,copPowAt(jExp)),induct(jExp,gen(pExp,intros(2,cancelBase)),gen(pExp,intros(2,obtain(qExp,and(power(x,jExp,qExp),eq(pExp,mul(qExp,x))),apply('power_peel',[x,jExp,pExp]),unpack([power(x,jExp,qExp),eq(pExp,mul(qExp,x))],'hyp',cancelIH))))));
const ysq=mul(y,y),ydvdYsq=witness(y,'rfl'),ydvdW=apply('dvd_trans',[y,ysq,w],[ydvdYsq,'hyp']);
const ydIff=apply('pell_y_dvd_iff',[a,d,n,idxT,x,y,z,w]);
const nt=forward(dvd(y,w),dvd(n,idxT),ydIff,ydvdW);
const zeroN=apply('dvd_zero_left',[idxT],[change(t=>dvd(t,idxT),n,0,'hyp',nt)]);
const zeroAns=change(t=>dvd(y,t),0,idxT,sym(zeroN),use('divides_zero',y));
const ypos=ltLe(0,n,y,pos(n,'hyp'),ygeAt(n,x,y));const yne=intro(mp(eq(0,y),ne(0,y,ypos),sym()));
const shiftedF=change(t=>F(t,z,w),idxT,mul(n,multK),sym(),'hyp');
const modResult=(k,p,j,q)=>{const [K,U,V,P,J,Q]=vars('K U V P J Q');return invoke([K,U,V,P,J,Q],[F(mul(n,K),U,V),Pow(K,P),sub(K,1,J),Pow(J,Q)],modGoal(K,U,V,P,Q),[k,z,w,p,j,q],[shiftedF,'hyp','hyp','hyp'],apply('pell_multiple_mod',[a,d,n,x,y]))};
const Hmod=right(MR(M2,z,pExp),modResult(multK,pExp,jExp,qExp));
const mod2=apply('nat_mod_eq_of_dvd',[M2,M3,w,rhsY(multK,qExp)],[witness(y,'rfl'),Hmod]);
const wZero=apply('dvd_mod_eq_zero_nat',[M2,w]);
const prodZero=mtrans(M2,rhsY(multK,qExp),w,0,msym(M2,w,rhsY(multK,qExp),mod2),wZero);
const prodDvd=apply('mod_eq_zero_dvd',[M2,rhsY(multK,qExp)],[prodZero]);
const cancelY=apply('mul_dvd_mul_cancel_left',[y,y,mul(multK,qExp)],[yne,change(t=>dvd(M2,t),rhsY(multK,qExp),mul(y,mul(multK,qExp)),'ring',prodDvd)]);
const cpYX=apply('coprime_symm',[x,y],[copAt(n,x,y)]);
const [JJexp,QQexp]=vars('JJexp QQexp');const ydK=invoke([JJexp,QQexp],[Pow(JJexp,QQexp),dvd(y,mul(multK,QQexp))],dvd(y,multK),[jExp,qExp],['hyp',cancelY],apply('pell_cancel_coprime_power',[x,y,multK],[cpYX]));
const ydT=change(t=>dvd(y,t),mul(multK,n),idxT,via(mul(n,multK),'ring','hyp'),apply('rp_dvd_mul',[y,multK,n],[ydK]));
const positiveN=factor(n,idxT,multK,readPow(multK,pExp,obtain(jExp,sub(multK,1,jExp),use('sub_total',multK,1),readPow(jExp,qExp,ydT))),nt);
lemma('pell_dvd_of_ysq',[a,d,n,idxT,x,y,z,w],[a1,param,F(n,x,y),F(idxT,z,w),dvd(mul(y,y),w)],dvd(y,idxT),cases(dvd(y,idxT),eq(n,0),zeroAns,positiveN));
const names=['pell_pair_total','pell_dvd_of_ysq'];lemma('scope_pell_dvd_square_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_dvd_square_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
