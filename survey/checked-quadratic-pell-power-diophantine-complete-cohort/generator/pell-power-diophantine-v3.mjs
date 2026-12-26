import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,cells} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {modEq as Mod, remainder as Rem, power as Pow, sub as Sub} from '../tools/graphs.mjs'
import {divides as dvd,either} from '../tools/sequence.mjs'
import {mtrans,msym,changeM,sameMod} from '../tools/modular.mjs'
import {readR,residuesEqual} from '../tools/mod-order.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
import {powPos} from '../tools/fact.mjs'
import {readPower} from '../tools/recursion.mjs'
import {zeroPower,peelPower} from '../tools/power.mjs'
import {pos,addRightCan,dvdLE,forward} from '../tools/divisibility.mjs'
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

const [b0,p0,k0,px0,py0,pp0]=vars('b0 p0 k0 px0 py0 pp0');
const dp=mul(mul(2,a),b0),dn=add(sq(b0),1);
const ep=(x,y,p)=>add(mul(a,y),p),en=(x,y,p)=>add(mul(b0,y),x);
const D=(x,y,p)=>{const k=v('factor');return ex(k,eq(add(ep(x,y,p),mul(dp,k)),add(en(x,y,p),mul(dn,k))))};
const Drel=(x,y,p,k)=>eq(add(ep(x,y,p),mul(dp,k)),add(en(x,y,p),mul(dn,k)));
const DP=n=>{const [x,y,p]=vars('x y power');return every([x,y,p],impl(F(n,x,y),Pow(b0,n,p),D(x,y,p)))};
const baseXY=apply('pell_pair_zero',[a,d,x,y]);
const dBase=rw(x,1,left(eq(y,0),baseXY),rw(y,0,right(eq(x,1),baseXY),rw(p0,1,zeroPower(b0,p0,'hyp'),witness(0))));
const qn=add(mul(b0,k0),py0),qX=f(px0,py0),qY=g(px0,py0),qP=mul(pp0,b0);
const leftPrev=add(ep(px0,py0,pp0),mul(dp,k0)),rightPrev=add(en(px0,py0,pp0),mul(dn,k0));
const pad=add(add(mul(a,px0),mul(d,py0)),add(py0,mul(mul(a,b0),py0)));
const expL=add(add(add(mul(a,px0),mul(sq(a),py0)),mul(b0,pp0)),mul(dp,qn));
const targetL=add(mul(b0,leftPrev),pad),targetR=add(mul(b0,rightPrev),pad);
const eqStep=via(expL,'ring',targetL,rw(sq(a),add(d,1),'hyp'),targetR,rw(leftPrev,rightPrev,'hyp'),'ring');
const [ix0,iy0,ip0]=vars('ix iy ip');
const getIH=invoke([ix0,iy0,ip0],[F(n,ix0,iy0),Pow(b0,n,ip0)],D(ix0,iy0,ip0),[px0,py0,pp0],['hyp','hyp'],'hyp');
const dNext=peel(x,y,px0,py0,peelPower(b0,n,p0,pp0,
 obtain(k0,Drel(px0,py0,pp0,k0),getIH,rw(x,qX,'hyp',rw(y,qY,'hyp',rw(p0,qP,'hyp',witness(qn,eqStep))))),'hyp'));
lemma('pell_power_difference_dvd',[a,d,b0],[param],all(n,DP(n)),induct(n,gens([x,y,p0],intros(2,dBase)),gens([x,y,p0],intros(2,dNext))));
const a1=lt(1,a);
const [sx,sy]=vars('sx sy');
const sqMono=(x,y,h)=>times(x,y,x,y,h,h);
const sqStrict=(x,y,h)=>leLt(sq(x),mul(x,y),sq(y),times(x,x,x,y,refl(x),weaken(x,y,h)),timesLt(x,y,y,y,h,leLt(0,x,y,zero(x),h),refl(y)));
lemma('pell_sq_le_reflect',[sx,sy],[le(sq(sx),sq(sy))],le(sx,sy),['dne',intro(conflict(sq(sy),sq(sx),sqStrict(sy,sx,notLe(sx,sy,'hyp')),'hyp'))]);
lemma('pell_sq_lt_reflect',[sx,sy],[lt(sq(sx),sq(sy))],lt(sx,sy),notLe(sy,sx,intro(conflict(sq(sx),sq(sy),'hyp',sqMono(sy,sx,'hyp')))));
// The reverse step is witnessed by natural u=a*x-d*y and v=a*y-x.
const [bb0,uu0,vv0]=vars('bb0 uu0 vv0');
const dExpr=add(sq(bb0),mul(2,bb0));
const bRel=addRightCan(d,dExpr,1,via(sq(a),sym(),sq(s(bb0)),rw(a,s(bb0),'hyp'),'ring'));
const bLeD=change(t=>le(sq(bb0),t),dExpr,d,sym(bRel),witness(mul(2,bb0)));
const lowerStep=leLt(mul(sq(bb0),sq(y)),mul(d,sq(y)),s(mul(d,sq(y))),times(sq(bb0),d,sq(y),sq(y),bLeD,refl(sq(y))),refl(s(mul(d,sq(y)))));
const xLowerSq=change(t=>lt(mul(sq(bb0),sq(y)),t),s(mul(d,sq(y))),sq(x),via(add(mul(d,sq(y)),1),'ring',sym()),lowerStep);
const lowX=apply('pell_sq_lt_reflect',[mul(bb0,y),x],[change(t=>lt(t,sq(x)),mul(sq(bb0),sq(y)),sq(mul(bb0,y)),'ring',xLowerSq)]);
// x<=a*y because 1<=y² (positive y).
const ySqPos=posMul(y,y,'hyp','hyp');
const upperBase=plus(mul(d,sq(y)),mul(d,sq(y)),1,sq(y),refl(mul(d,sq(y))),ySqPos);
const upperMid=change(t=>le(add(mul(d,sq(y)),1),t),add(mul(d,sq(y)),sq(y)),mul(add(d,1),sq(y)),'ring',upperBase);
const upperLast=change(t=>le(add(mul(d,sq(y)),1),mul(t,sq(y))),add(d,1),sq(a),sym(),upperMid);
const upperSq=convert(sq(x),sq(mul(a,y)),add(mul(d,sq(y)),1),mul(sq(a),sq(y)),upperLast,'hyp','ring');
const upperX=apply('pell_sq_le_reflect',[x,mul(a,y)],[upperSq]);
// (d*y)² <= (a*x)² by x²=d*y²+1, a²=d+1.
const upperDY=mul(sq(d),sq(y)),dyExpanded=add(add(upperDY,mul(d,sq(y))),add(d,1));
const dyIdentity=via(mul(sq(a),sq(x)),'ring',mul(add(d,1),add(mul(d,sq(y)),1)),rw(sq(a),add(d,1),'hyp',rw(sq(x),add(mul(d,sq(y)),1),'hyp')),'ring');
const dyLeAX=apply('pell_sq_le_reflect',[mul(d,y),mul(a,x)],[convert(sq(mul(d,y)),sq(mul(a,x)),upperDY,dyExpanded,witness(add(mul(d,sq(y)),add(d,1))),'ring',sym(dyIdentity))]);
const uEq=eq(add(mul(d,y),uu0),mul(a,x)),vEq=eq(add(x,vv0),mul(a,y));
// v+x=a*y=(b+1)*y<y+x.
const vSmall=cancelLt(vv0,y,x,change(t=>lt(t,add(y,x)),add(y,mul(bb0,y)),add(vv0,x),via(mul(s(bb0),y),'ring',mul(a,y),rw(a,s(bb0),'hyp'),add(x,vv0),sym(),'ring'),change(t=>lt(t,add(y,x)),add(mul(bb0,y),y),add(y,mul(bb0,y)),'ring',change(t=>lt(add(mul(bb0,y),y),t),add(x,y),add(y,x),'ring',plusLt(mul(bb0,y),x,y,y,lowX,refl(y))))));
const fU=f(uu0,vv0),gU=g(uu0,vv0),kX=add(mul(mul(a,d),y),mul(d,x)),kY=add(mul(d,y),mul(a,x));
const fEq=addRightCan(fU,x,kX,via(add(mul(a,add(mul(d,y),uu0)),mul(d,add(x,vv0))),'ring',add(mul(a,mul(a,x)),mul(d,mul(a,y))),rw(add(mul(d,y),uu0),mul(a,x),'hyp',rw(add(x,vv0),mul(a,y),'hyp')),add(mul(sq(a),x),mul(d,mul(a,y))),'ring',add(mul(add(d,1),x),mul(d,mul(a,y))),rw(sq(a),add(d,1),'hyp'),'ring'));
const gEq=addRightCan(gU,y,kY,via(add(add(mul(d,y),uu0),mul(a,add(x,vv0))),'ring',add(mul(a,x),mul(a,mul(a,y))),rw(add(mul(d,y),uu0),mul(a,x),'hyp',rw(add(x,vv0),mul(a,y),'hyp')),add(mul(a,x),mul(sq(a),y)),'ring',add(mul(a,x),mul(add(d,1),y)),rw(sq(a),add(d,1),'hyp'),'ring'));
const uCross=mul(2,mul(mul(mul(a,d),uu0),vv0));
const normL=add(add(add(mul(sq(a),sq(uu0)),uCross),mul(sq(d),sq(vv0))),mul(d,sq(vv0)));
const normR=add(add(add(sq(uu0),mul(d,sq(uu0))),uCross),mul(mul(d,sq(a)),sq(vv0)));
const normIdentity=via(normL,'ring',normR,rw(sq(a),add(d,1),'hyp'),'ring');
const normBack=addRightCan(sq(uu0),add(mul(d,sq(vv0)),1),mul(d,sq(y)),via(add(sq(uu0),mul(d,sq(gU))),rw(gU,y,gEq),add(sq(fU),mul(d,sq(vv0))),sym(normIdentity),add(sq(x),mul(d,sq(vv0))),rw(fU,x,fEq),add(add(mul(d,sq(y)),1),mul(d,sq(vv0))),rw(sq(x),add(mul(d,sq(y)),1),'hyp'),'ring'));
lemma('pell_solution_predecessor',[a,d,x,y],[a1,param,inv(x,y),lt(0,y)],exists([uu0,vv0],conj(lt(vv0,y),inv(uu0,vv0),eq(f(uu0,vv0),x),eq(g(uu0,vv0),y))),
 obtain(bb0,eq(a,s(bb0)),posPred(a,leLt(0,1,a,zero(1),'hyp')),gap(uu0,mul(d,y),mul(a,x),gap(vv0,x,mul(a,y),witnesses([uu0,vv0],pack(vSmall,normBack,fEq,gEq)),upperX),dyLeAX)));
const [px,py,pn,pu,pv]=vars('px py pn pu pv');
const goal=(x,y)=>{const t=v('index');return ex(t,F(t,x,y));};
const prop=y=>{const t=v('coordinate');return all(t,imp(inv(t,y),goal(t,y)));};
const descentStep=(cur,ih)=>{
 const xSq1=via(add(mul(d,sq(cur)),1),'hyp',rw(cur,0,'hyp'));
 const x1=eqLE(px,1,apply('pell_sq_le_reflect',[px,1],[fromEq(sq(px),sq(1),via(1,xSq1,'ring'))]),apply('pell_sq_le_reflect',[1,px],[fromEq(sq(1),sq(px),via(1,'ring',sym(xSq1)))]));
 const base=witness(0,change(t=>F(0,px,t),0,cur,sym(),change(t=>F(0,t,0),1,px,sym(x1),use('pell_pair_start',a,d))));
 const recur=invoke([py],[inv(py,pv)],goal(py,pv),[pu],['hyp'],ih(pv,'hyp'));
 const step=obtain(pn,F(pn,pu,pv),recur,witness(s(pn),change(t=>F(s(pn),px,t),g(pu,pv),cur,'hyp',change(t=>F(s(pn),t,g(pu,pv)),f(pu,pv),px,'hyp',apply('pell_pair_step',[a,d,pn,pu,pv])))));
 const pred=obtainAll([pu,pv],conj(lt(pv,cur),inv(pu,pv),eq(f(pu,pv),px),eq(g(pu,pv),cur)),apply('pell_solution_predecessor',[a,d,px,cur],['hyp','hyp','hyp',pos(cur,'hyp')]),unpack([lt(pv,cur),inv(pu,pv),eq(f(pu,pv),px),eq(g(pu,pv),cur)],'hyp',step));
 return gen(px,intro(cases(goal(px,cur),eq(cur,0),base,pred)));
};
lemma('pell_solution_complete',[a,d],[a1,param],all(y,prop(y)),strongInduction(prop,descentStep));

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

const mm=v('modulus'), baseB=v('baseB'), ee=v('radicandB');
const mmul=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_mul',[m,a,b,c,d],[p,q]),madd=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_add',[m,a,b,c,d],[p,q]),mref=(m,x)=>use('nat_mod_eq_refl',m,x),MR=(m,a,b)=>Mod(m,a,b),mCan=(m,a,b,k,p)=>apply('nat_mod_eq_add_right_cancel_prime',[m,a,b,k],[p]);
const modA=change(t=>MR(mm,t,1),add(mul(mm,1),1),a,via(add(mm,1),'ring',sym()),use('nat_mod_eq_modulus_mul_add',mm,1,1));
const modD=mCan(mm,d,0,1,changeM(mm,add(d,1),add(0,1),mul(a,a),mul(1,1),mmul(mm,a,1,a,1,modA,modA),'hyp','ring'));
const firstAt=n=>{const [X,Y]=vars('X Y');return every([X,Y],imp(F(n,X,Y),and(MR(mm,X,1),MR(mm,Y,n))))};
const baseH=apply('pell_pair_zero',[a,d,x,y]);
const initFirst=both(sameMod(mm,x,1,left(eq(y,0),baseH)),sameMod(mm,y,0,right(eq(x,1),baseH)));
const [ix,iy]=vars('ix iy');const firstIH=invoke([ix,iy],[F(n,ix,iy)],and(MR(mm,ix,1),MR(mm,iy,n)),[U,V],['hyp'],'hyp');
const firstX=madd(mm,mul(U,a),mul(1,1),mul(d,V),mul(0,V),mmul(mm,U,1,a,1,left(MR(mm,V,n),firstIH),modA),mmul(mm,d,0,V,V,modD,mref(mm,V)));
const firstY=madd(mm,U,1,mul(V,a),mul(n,1),left(MR(mm,V,n),firstIH),mmul(mm,V,n,a,1,right(MR(mm,U,1),firstIH),modA));
const firstStep=both(changeM(mm,z,1,f(U,V),add(mul(1,1),mul(0,V)),firstX,sym(),'ring'),changeM(mm,w,s(n),g(U,V),add(1,mul(n,1)),firstY,sym(),'ring'));
lemma('pell_mod_pred_pair',[a,d,mm],[eq(a,add(mm,1)),param],all(n,firstAt(n)),induct(n,gens([x,y],intro(initFirst)),gens([z,w],intro(peel(z,w,U,V,firstStep)))));

// x_n dominates a^n; positive strict power base comparison.
const [pN,pX,pY,pV,pU]=vars('pN pX pY pV pU');
const LPow=n=>{const [x,y,z]=vars('x y z');return every([x,y,z],impl(F(n,x,y),Pow(a,n,z),le(z,x)))};
const lower0=fromEq(pV,pX,via(1,zeroPower(a,pV),sym(left(eq(pY,0),apply('pell_pair_zero',[a,d,pX,pY])))));
const [liX,liY,liV]=vars('liX liY liV');
const lowerIH=invoke([liX,liY,liV],[F(n,liX,liY),Pow(a,n,liV)],le(liV,liX),[U,V,pU],['hyp','hyp'],'hyp');
const lowerNext=peel(pX,pY,U,V,peelPower(a,n,pV,pU,convert(pV,pX,mul(pU,a),f(U,V),trans(mul(pU,a),mul(U,a),f(U,V),times(pU,U,a,a,lowerIH,refl(a)),witness(mul(d,V))),'hyp',sym()),'hyp'));
lemma('pell_x_ge_pow',[a,d],[],all(n,LPow(n)),induct(n,gens([pX,pY,pV],intros(2,lower0)),gens([pX,pY,pV],intros(2,lowerNext))));
const [loB,hiB,idx0,pLo,pHi,pred0,vLo,vHi]=vars('loB hiB idx0 pLo pHi pred0 vLo vHi');
const strictPowMono=invoke([liV,pV,pX],[Pow(loB,liV,pV),Pow(hiB,liV,pX)],le(pV,pX),[pred0,vLo,vHi],['hyp','hyp'],apply('power_mono_base',[loB,hiB],[weaken(loB,hiB,'hyp')]));
const strictProd=timesLt(loB,hiB,vLo,vHi,'hyp',powPos(loB,pred0,vLo,'hyp','hyp'),strictPowMono);
const strictPowStep=change(t=>lt(t,pHi),mul(vLo,loB),pLo,sym(),change(t=>lt(mul(vLo,loB),t),mul(vHi,hiB),pHi,sym(),change(t=>lt(t,mul(vHi,hiB)),mul(loB,vLo),mul(vLo,loB),'ring',change(t=>lt(mul(loB,vLo),t),mul(hiB,vHi),mul(vHi,hiB),'ring',strictProd))));
const loPr=change(t=>Pow(loB,t,pLo),idx0,s(pred0),'hyp','hyp'),hiPr=change(t=>Pow(hiB,t,pHi),idx0,s(pred0),'hyp','hyp');
lemma('pell_power_strict_base',[loB,hiB,idx0,pLo,pHi],[lt(0,loB),lt(loB,hiB),lt(0,idx0),Pow(loB,idx0,pLo),Pow(hiB,idx0,pHi)],lt(pLo,pHi),
 obtain(pred0,eq(idx0,s(pred0)),posPred(idx0,'hyp'),peelPower(loB,pred0,pLo,vLo,peelPower(hiB,pred0,pHi,vHi,strictPowStep,hiPr),loPr)));
// The strict modulus bound from positive exponent and p<a.
const [bdA,bdB,bdN,bdP,bdC,bdQ]=vars('boundA boundB boundN boundP boundC boundQ');
const DN=b=>add(mul(b,b),1),DP2=(a,b)=>mul(mul(2,a),b);
const bMono=apply('power_mono_exponent',[bdB,1,bdN,bdB,bdP],['hyp','hyp',use('power_at_one',bdB),'hyp']);
const bLT=leLt(bdB,bdP,bdA,bMono,'hyp');
const bPad=add(add(mul(bdC,bdC),mul(3,bdC)),mul(bdQ,add(mul(2,bdC),1)));
const bBound=obtain(bdC,eq(bdB,s(bdC)),posPred(bdB,'hyp'),gap(bdQ,s(bdB),bdA,witness(bPad,rw(bdA,add(s(bdB),bdQ),sym(),rw(bdB,s(bdC),'hyp'))),bLT));
lemma('pell_power_strict_modulus_bound',[bdA,bdB,bdN,bdP],[lt(0,bdB),lt(0,bdN),lt(bdP,bdA),Pow(bdB,bdN,bdP)],lt(add(bdP,DN(bdB)),DP2(bdA,bdB)),ltLe(add(bdP,DN(bdB)),add(bdA,DN(bdB)),DP2(bdA,bdB),plusLt(bdP,bdA,DN(bdB),DN(bdB),'hyp',refl(DN(bdB))),bBound));
// Reusable congruence output from the universal signed relation and actual positive t.
const [ca,cd,cb,cn,cx0,cy0,cp0,ct,cc0,ck]=vars('ca cd cb cn cx cy cp ct difference multiplier');
const Crel=(k)=>eq(add(add(mul(ca,cy0),cp0),mul(DP2(ca,cb),k)),add(add(mul(cb,cy0),cx0),mul(DN(cb),k)));
const cgoal=MR(ct,cx0,add(mul(cy0,cc0),cp0));
const pad0=add(mul(cb,cy0),mul(DN(cb),ck)),rhs0=add(add(mul(cy0,cc0),cp0),mul(ct,ck));
const cEq=addRightCan(cx0,rhs0,pad0,via(add(add(mul(cb,cy0),cx0),mul(DN(cb),ck)),'ring',add(add(mul(ca,cy0),cp0),mul(DP2(ca,cb),ck)),sym(),add(add(mul(add(cb,cc0),cy0),cp0),mul(add(ct,DN(cb)),ck)),rw(DP2(ca,cb),add(ct,DN(cb)),'hyp',rw(ca,add(cb,cc0),'hyp')),'ring'));
const cDvd=invoke([liV,liX,liY,pV],[graph(ca,cd,liV,liX,liY),Pow(cb,liV,pV)],ex(ck,eq(add(add(mul(ca,liY),pV),mul(DP2(ca,cb),ck)),add(add(mul(cb,liY),liX),mul(DN(cb),ck)))),[cn,cx0,cy0,cp0],['hyp','hyp'],apply('pell_power_difference_dvd',[ca,cd,cb],['hyp']));
lemma('pell_power_modulus_congruence',[ca,cd,cb,cn,cx0,cy0,cp0,ct,cc0],[eq(sq(ca),add(cd,1)),graph(ca,cd,cn,cx0,cy0),Pow(cb,cn,cp0),eq(ca,add(cb,cc0)),eq(DP2(ca,cb),add(ct,DN(cb)))],cgoal,
 obtain(ck,Crel(ck),cDvd,witnesses([0,ck],via(cx0,'ring',rhs0,cEq,'ring'))));
// General helpers instantiate graph theorems at new base and d.
const readPellAt=(A,D,I,X,Y,body)=>obtainAll([X,Y],graph(A,D,I,X,Y),use('pell_pair_total',A,D,I),body);
const lowerPow=(A,D,I,X,Y,P,ph='hyp',qh='hyp')=>invoke([liV,liX,liY,pV],[graph(A,D,liV,liX,liY),Pow(A,liV,pV)],le(pV,liX),[I,X,Y,P],[ph,qh],use('pell_x_ge_pow',A,D));
const modY=(A,D,M,I,X,Y,baseEq,prm,ph='hyp')=>right(MR(M,X,1),invoke([liV,liX,liY],[graph(A,D,liV,liX,liY)],and(MR(M,liX,1),MR(M,liY,liV)),[I,X,Y],[ph],apply('pell_mod_pred_pair',[A,D,M],[baseEq,prm])));
const normAt=(A,D,I,X,Y,prm,ph='hyp')=>invoke([liV,liX,liY],[graph(A,D,liV,liX,liY)],eq(sq(liX),add(mul(D,sq(liY)),1)),[I,X,Y],[ph],apply('pell_pair_norm_invariant',[A,D],[prm]));
const modZeroDvd=(M,X,p)=>forward(MR(M,X,0),dvd(M,X),use('nat_mod_eq_zero_iff_dvd',M,X),p);
// Positive w>=base, exponent; A is the Pell first coordinate at index w.
const [wb,wk,ww,wd,wA,wY,wP,wQ,wR]=vars('base exponent w d A Y power pw qw');
const wBase=s(ww),wPrm=eq(sq(wBase),add(wd,1)),wF=graph(wBase,wd,ww,wA,wY);
const wPos=ltLe(0,wb,ww,'hyp','hyp'),wBA=leLt(wb,ww,wBase,'hyp',refl(wBase));
const wPowerLe=apply('power_mono_exponent',[wb,wk,ww,wP,wQ],['hyp','hyp','hyp','hyp']);
const wPowerLt=apply('pell_power_strict_base',[wb,wBase,ww,wQ,wR],['hyp',wBA,wPos,'hyp','hyp']);
const wXA=ltLe(wP,wR,wA,leLt(wP,wQ,wR,wPowerLe,wPowerLt),lowerPow(wBase,wd,ww,wA,wY,wR));
const wBaseLe=apply('power_mono_exponent',[wBase,1,ww,wBase,wR],[posSucc(ww),wPos,use('power_at_one',wBase),'hyp']);
const wA1=ltLe(1,wBase,wA,succLe(1,ww,wPos),trans(wBase,wR,wA,wBaseLe,lowerPow(wBase,wd,ww,wA,wY,wR)));
const wBLe=trans(wb,wP,wA,apply('power_mono_exponent',[wb,1,wk,wb,wP],['hyp','hyp',use('power_at_one',wb),'hyp']),weaken(wP,wA,wXA));
const wDvd=modZeroDvd(ww,wY,mtrans(ww,wY,ww,0,modY(wBase,wd,ww,ww,wA,wY,'ring','hyp'),use('nat_modulus_mod_eq_zero',ww)));
const wNorm=normAt(wBase,wd,ww,wA,wY,'hyp');
const wBound=apply('pell_power_strict_modulus_bound',[wA,wb,wk,wP],['hyp','hyp',wXA,'hyp']);
const fwdGoal=conj(lt(1,wA),le(wb,wA),dvd(ww,wY),eq(sq(wA),add(mul(wd,sq(wY)),1)),lt(add(wP,DN(wb)),DP2(wA,wb)));
lemma('pell_power_forward_witnesses',[wb,wk,ww,wd,wA,wY,wP],[lt(0,wb),lt(0,wk),le(wb,ww),le(wk,ww),wPrm,wF,Pow(wb,wk,wP)],fwdGoal,readPower(wb,ww,wQ,readPower(wBase,ww,wR,pack(wA1,wBLe,wDvd,wNorm,wBound))));
// Backward direction: use the complete Pell solution graph to recover an index j>=w.
const [rz,ra,rd,rt,rc,rx,ry,rm,rj,rP,rQ,rR]=vars('z A dA t c X Y m j power Pj Qj');
const wY0=mul(ww,rz),rF=graph(wBase,wd,rj,ra,wY0),rNorm=eq(sq(ra),add(mul(wd,sq(wY0)),1));
const rBase1=succLe(1,ww,wPos);
const rComplete=invoke([liY,liX],[eq(sq(liX),add(mul(wd,sq(liY)),1))],ex(rj,graph(wBase,wd,rj,liX,liY)),[wY0,ra],['hyp'],apply('pell_solution_complete',[wBase,wd],[rBase1,'hyp']));
const rZeroBad=intro(conflict(1,ra,'hyp',fromEq(ra,1,left(eq(wY0,0),apply('pell_pair_zero',[wBase,wd,ra,wY0],[change(t=>graph(wBase,wd,t,ra,wY0),rj,0,'hyp','hyp')])))));
const rPos=pos(rj,rZeroBad);
const rMod=modY(wBase,wd,ww,rj,ra,wY0,'ring','hyp');
const rDvd=modZeroDvd(ww,rj,mtrans(ww,rj,wY0,0,msym(ww,wY0,rj,rMod),witnesses([0,rz])));
const rWLe=dvdLE(ww,rj,rDvd,rZeroBad);
const rKLe=trans(wk,ww,rj,'hyp',rWLe);
const rPLe=apply('power_mono_exponent',[wb,wk,rj,rP,rQ],['hyp',rKLe,'hyp','hyp']);
const rPLt=apply('pell_power_strict_base',[wb,wBase,rj,rQ,rR],['hyp',wBA,rPos,'hyp','hyp']);
const rPA=ltLe(rP,rR,ra,leLt(rP,rQ,rR,rPLe,rPLt),lowerPow(wBase,wd,rj,ra,wY0,rR));
const rStrict=apply('pell_power_strict_modulus_bound',[ra,wb,wk,rP],['hyp','hyp',rPA,'hyp']);
const rPt=cancelLt(rP,rt,DN(wb),change(t=>lt(add(rP,DN(wb)),t),DP2(ra,wb),add(rt,DN(wb)),'hyp',rStrict));
const rBLe=trans(wb,rP,ra,apply('power_mono_exponent',[wb,1,wk,wb,rP],['hyp','hyp',use('power_at_one',wb),'hyp']),weaken(rP,ra,rPA));
const rCEq=sym(mp(le(wb,ra),left(imp(le(ra,wb),eq(rc,0)),'hyp'),rBLe));
const rAlt=apply('pell_power_modulus_congruence',[ra,rd,wb,wk,rx,ry,rP,rt,rc],['hyp','hyp','hyp',rCEq,'hyp']);
const rMods=mtrans(rt,add(mul(ry,rc),rP),rx,add(mul(ry,rc),rm),msym(rt,rx,add(mul(ry,rc),rP),rAlt),'hyp');
const rCancel=apply('nat_mod_eq_add_left_cancel_prime',[rt,rP,rm,mul(ry,rc)],[rMods]);
const rFinal=apply('nat_mod_eq_eq_of_lt_of_lt',[rt,rP,rm],[rCancel,rPt,'hyp']);
lemma('pell_power_backward_exact',[wb,wk,ww,wd,rz,ra,rd,rt,rc,rx,ry,rm,rP],[lt(0,wb),lt(0,wk),le(wb,ww),le(wk,ww),wPrm,rNorm,lt(1,ra),eq(sq(ra),add(rd,1)),Sub(ra,wb,rc),eq(DP2(ra,wb),add(rt,DN(wb))),lt(rm,rt),graph(ra,rd,wk,rx,ry),MR(rt,rx,add(mul(ry,rc),rm)),Pow(wb,wk,rP)],eq(rP,rm),
 obtain(rj,rF,rComplete,readPower(wb,rj,rQ,readPower(wBase,rj,rR,rFinal))));
const names=['pell_pair_total','power_total','pell_power_forward_witnesses','pell_power_modulus_congruence','pell_power_backward_exact'];
lemma('scope_pell_power_diophantine_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_power_diophantine_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'legacy'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
