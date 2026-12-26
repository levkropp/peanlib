import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,cells} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {modEq as Mod, remainder as Rem} from '../tools/graphs.mjs'
import {divides as dvd,either} from '../tools/sequence.mjs'
import {mtrans,msym,changeM,sameMod} from '../tools/modular.mjs'
import {readR,residuesEqual} from '../tools/mod-order.mjs'
import {pos,addRightCan} from '../tools/divisibility.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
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
const names=['pell_pair_total','pell_solution_complete'];lemma('scope_pell_solution_complete_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_solution_complete_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'legacy'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
