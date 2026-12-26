import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,cells} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {remainder as Rem,modEq as Mod} from '../tools/graphs.mjs'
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

const m=v('m'),a1=lt(1,a),positive=lt(0,a),xp=x=>lt(0,x),yp=y=>le(0,y);
const xPosAt=n=>{const [X,Y]=vars('X Y');return every([X,Y],imp(F(n,X,Y),xp(X)))};
const zH=apply('pell_pair_zero',[a,d,x,y]);
const basePos=change(t=>xp(t),1,x,sym(left(eq(y,0),zH)),posSucc(0));
const [xx,yy,zz,ww]=vars('xx yy zz ww');const IHPos=invoke([xx,yy],[F(n,xx,yy)],xp(xx),[U,V],['hyp'],'hyp');
const mulPos=posMul(U,a,IHPos,ltLe(0,1,a,posSucc(0),weaken(1,a,'hyp')));
const stepPos=change(t=>xp(t),f(U,V),z,sym(),ltLe(0,mul(U,a),f(U,V),mulPos,convert(mul(U,a),f(U,V),add(mul(U,a),0),f(U,V),plus(mul(U,a),mul(U,a),0,mul(d,V),refl(mul(U,a)),zero(mul(d,V))))));
lemma('pell_x_positive',[a,d],[a1],all(n,xPosAt(n)),induct(n,gens([x,y],intro(basePos)),gens([z,w],intro(peel(z,w,U,V,stepPos)))));
const getPos=(n,x,y,h='hyp')=>{const K=v('K');return invoke([xx,yy],[F(n,xx,yy)],xp(xx),[x,y],[h],spec(K,xPosAt(K),n,apply('pell_x_positive',[a,d],['hyp'])))};
const lx=lt(x,f(x,y)),ly=lt(y,g(x,y)),x1=getPos(n,x,y);
const Xbound=trans(s(x),add(x,x),f(x,y),convert(s(x),add(x,x),add(x,1),add(x,x),plus(x,x,1,x,refl(x),x1)),trans(add(x,x),mul(x,a),f(x,y),convert(add(x,x),mul(x,a),mul(x,2),mul(x,a),times(x,x,2,a,refl(x),'hyp')),convert(mul(x,a),f(x,y),add(mul(x,a),0),f(x,y),plus(mul(x,a),mul(x,a),0,mul(d,y),refl(mul(x,a)),zero(mul(d,y))))));
const Ybound=convert(s(y),g(x,y),add(1,y),g(x,y),plus(1,x,y,mul(y,a),x1,convert(y,mul(y,a),mul(y,1),mul(y,a),times(y,y,1,a,refl(y),weaken(1,a,'hyp')))));
lemma('pell_pair_order_step',[a,d,n,x,y],[a1,F(n,x,y)],and(lx,ly),both(Xbound,Ybound));
const xBound=n=>{const [X,Y]=vars('X Y');return every([X,Y],imp(F(n,X,Y),lt(n,X)))};
const yBound=n=>{const [X,Y]=vars('X Y');return every([X,Y],imp(F(n,X,Y),le(n,Y)))};
const IHX=invoke([xx,yy],[F(n,xx,yy)],lt(n,xx),[U,V],['hyp'],'hyp'),IHY=invoke([xx,yy],[F(n,xx,yy)],le(n,yy),[U,V],['hyp'],'hyp');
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

const j0=v('j0'),i0=v('i0'),xm=v('xm'),ym=v('ym'),ri=v('ri'),rj=v('rj');
const monoAt2=(m,n,x,y,z,w,p='hyp',q='hyp',h='hyp')=>{const [N,M,X,Y,Z,W]=vars('N M X Y Z W');return invoke([N,M,X,Y,Z,W],[lt(M,N),F(M,X,Y),F(N,Z,W)],and(lt(X,Z),lt(Y,W)),[n,m,x,y,z,w],[h,p,q],apply('pell_pair_monotone',[a,d],['hyp']))};
const xlt=left(lt(y,w),monoAt2(i0,j0,x,y,z,w));const zlt=left(lt(w,ym),monoAt2(j0,n,z,w,xm,ym));const xiLt=ltLe(x,z,xm,xlt,weaken(z,xm,zlt));
const remEq=(a,m,r,h)=>{const K=v('K');return invoke([K],[Rem(a,m,K)],eq(K,a),[r],['hyp'],apply('nat_mod_eq_of_mod_eq',[a,a,m],[use('nat_mod_eq_refl',m,a),h]))};
const riEq=remEq(x,xm,ri,xiLt),rjEq=remEq(z,xm,rj,zlt);
const resLt=change(t=>lt(t,rj),x,ri,sym(riEq),change(t=>lt(x,t),z,rj,sym(rjEq),xlt));
lemma('pell_residue_mono_small',[a,d,i0,j0,n,x,y,z,w,xm,ym,ri,rj],[a1,lt(i0,j0),lt(j0,n),F(i0,x,y),F(j0,z,w),F(n,xm,ym),Rem(x,xm,ri),Rem(z,xm,rj)],lt(ri,rj),resLt);
const param=eq(mul(a,a),add(d,1));const twoGe=trans(2,4,mul(a,a),witness(2),convert(4,mul(a,a),mul(2,2),mul(a,a),times(2,a,2,a,'hyp','hyp')));const dPos=cancel(1,d,1,convert(add(1,1),add(d,1),2,mul(a,a),twoGe,'ring','hyp'));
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
const names=['pell_pair_total','pell_residue_mono_small','pell_eq_double_next'];lemma('scope_pell_residue_basic_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_residue_basic_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
