import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,cells} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {modEq as MR,power,sub} from '../tools/graphs.mjs'
import {mtrans,msym,changeM,sameMod} from '../tools/modular.mjs'
import {subEq} from '../tools/truncated.mjs'
import {pos} from '../tools/divisibility.mjs'
import {samePower} from '../tools/recursion.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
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

const k0=v('k0'),p0=v('p0'),j0=v('j0'),q0=v('q0'),p1=v('p1'),j1=v('j1'),q1=v('q1'),M2=mul(y,y),M3=mul(M2,y);
const Pow=(n,z)=>power(x,n,z),mref=(m,x)=>use('nat_mod_eq_refl',m,x),madd=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_add',[m,a,b,c,d],[p,q]),mr=(m,a,b,k,p)=>apply('nat_mod_eq_mul_right',[m,a,b,k],[p]),rhsY=(k,q)=>mul(mul(k,q),y),modGoal=(k,u,v,p,q)=>and(MR(M2,u,p),MR(M3,v,rhsY(k,q)));
const propAt=k=>{const [U,V,P,J,Q]=vars('U V P J Q');return every([U,V,P,J,Q],impl(F(mul(m,k),U,V),Pow(k,P),sub(k,1,J),Pow(J,Q),modGoal(k,U,V,P,Q)))};
const F0=change(t=>F(t,z,w),mul(m,0),0,'ring','hyp'),zeroH=apply('pell_pair_zero',[a,d,z,w],[F0]),xp0=left(eq(w,0),zeroH),yp0=right(eq(z,1),zeroH),pow0=apply('power_at_zero',[x,p1]);
const baseX=sameMod(M2,z,p1,via(1,xp0,sym(pow0))),baseY=sameMod(M3,w,rhsY(0,q1),via(0,yp0,'ring'));
const readPair=(k,u,v,body)=>{const [I,X,Y]=vars('I X Y');return obtainAll([u,v],F(k,u,v),spec(I,exists([X,Y],F(I,X,Y)),k,use('pell_pair_total',a,d)),body)};
const readPow=(k,p,body)=>{const [I,P]=vars('I P');return obtain(p,Pow(k,p),spec(I,ex(P,Pow(I,P)),k,use('power_total',x)),body)};
const [UU,VV,PP,JJ,QQ]=vars('UU VV PP JJ QQ');const HMod=invoke([UU,VV,PP,JJ,QQ],[F(mul(m,k0),UU,VV),Pow(k0,PP),sub(k0,1,JJ),Pow(JJ,QQ)],modGoal(k0,UU,VV,PP,QQ),[U,V,p0,j0,q0],['hyp','hyp','hyp','hyp'],'hyp');
const xmod=left(MR(M3,V,rhsY(k0,q0)),HMod),ymod=right(MR(M2,U,p0),HMod);
const nextPow=apply('power_at_succ',[x,k0,p0,p1]);
const j1Eq=mp(eq(add(1,j1),add(1,k0)),use('add_left_cancel',j1,k0,1),via(s(k0),subEq(s(k0),1,j1,posSucc(k0),'hyp'),'ring'));
const q1Eq=samePower(x,k0,q1,p0,change(t=>Pow(t,q1),j1,k0,j1Eq,'hyp'),'hyp');
const j0Eq=subEq(k0,1,j0,pos(k0,'hyp'),'hyp');
const predPow=change(t=>Pow(t,mul(q0,x)),s(j0),k0,via(add(1,j0),'ring',j0Eq),apply('power_step',[x,j0,q0]));
const q0MulEq=samePower(x,k0,mul(q0,x),p0,predPow,'hyp');
const kqEq=cases(eq(mul(mul(k0,q0),x),mul(k0,p0)),eq(k0,0),rw(k0,0,'hyp'),via(mul(k0,mul(q0,x)),'ring',rw(mul(q0,x),p0,q0MulEq)));
const nextF=change(t=>F(t,z,w),mul(m,s(k0)),add(mul(m,k0),m),'ring','hyp');
const addAt=(m,n,x,y,u,v,z,w,p='hyp',q='hyp',r='hyp')=>{const [N,U,V,Z,W]=vars('N U V Z W');return invoke([N,U,V,Z,W],[F(N,U,V),F(add(m,N),Z,W)],eqAdd(x,y,U,V,Z,W),[n,u,v,z,w],[q,r],apply('pell_pair_add',[a,d,m,x,y],[p]))};
const Hnext=addAt(mul(m,k0),m,U,V,x,y,z,w,'hyp','hyp',nextF);
const modV2=apply('nat_mod_eq_of_dvd',[M2,M3,V,rhsY(k0,q0)],[witness(y,'rfl'),ymod]);
const VyMul=mr(M2,V,rhsY(k0,q0),y,modV2);
const VyZero=apply('dvd_mod_eq_zero_nat',[M2,mul(rhsY(k0,q0),y)],[witness(mul(k0,q0),'ring')]);
const VyMod=mtrans(M2,mul(V,y),mul(rhsY(k0,q0),y),0,VyMul,VyZero);
const dVy=apply('nat_mod_eq_mul_left',[M2,mul(V,y),0,d],[VyMod]);
const xTerm=mr(M2,U,p0,x,xmod);
const xSum=madd(M2,mul(U,x),mul(p0,x),mul(d,mul(V,y)),mul(d,0),xTerm,dVy);
const nextX=changeM(M2,z,p1,add(mul(U,x),mul(d,mul(V,y))),add(mul(p0,x),mul(d,0)),xSum,via(eqProdX(U,V,x,y),'ring',sym(left(eq(w,eqProdY(U,V,x,y)),Hnext))),via(mul(p0,x),'ring',sym(nextPow)));
const UyTerm=apply('nat_mod_eq_mul_right_prime',[M2,U,p0,y],[xmod]);
const VxTerm=mr(M3,V,rhsY(k0,q0),x,ymod);
const yTargetEq=via(mul(mul(mul(k0,q0),x),y),'ring',rw(mul(mul(k0,q0),x),mul(k0,p0),kqEq));
const Vx=changeM(M3,mul(V,x),rhsY(k0,p0),mul(V,x),mul(rhsY(k0,q0),x),VxTerm,'rfl',yTargetEq);
const ySum=madd(M3,mul(U,y),mul(p0,y),mul(V,x),rhsY(k0,p0),UyTerm,Vx);
const nextY=changeM(M3,w,rhsY(s(k0),q1),add(mul(U,y),mul(V,x)),add(mul(p0,y),rhsY(k0,p0)),ySum,sym(right(eq(z,eqProdX(U,V,x,y)),Hnext)),rw(p0,q1,sym(q1Eq)));
const multipleStep=readPair(mul(m,k0),U,V,readPow(k0,p0,obtain(j0,sub(k0,1,j0),use('sub_total',k0,1),readPow(j0,q0,both(nextX,nextY)))));
lemma('pell_multiple_mod',[a,d,m,x,y],[F(m,x,y)],all(k0,propAt(k0)),induct(k0,gens([z,w,p1,j1,q1],intros(4,both(baseX,baseY))),gens([z,w,p1,j1,q1],intros(4,multipleStep))));
const xyModAt=(k,u,v,p,j,q)=>{const [K,U,V,P,J,Q]=vars('K U V P J Q');return invoke([K,U,V,P,J,Q],[F(mul(m,K),U,V),Pow(K,P),sub(K,1,J),Pow(J,Q)],modGoal(K,U,V,P,Q),[k,u,v,p,j,q],['hyp','hyp','hyp','hyp'],apply('pell_multiple_mod',[a,d,m,x,y]))};
const Y3=right(MR(M2,z,p0),xyModAt(y,z,w,p0,j0,q0));
const yAt2=apply('nat_mod_eq_of_dvd',[M2,M3,w,rhsY(y,q0)],[witness(y,'rfl'),Y3]);
const ySqZero=apply('dvd_mod_eq_zero_nat',[M2,rhsY(y,q0)],[witness(q0,'ring')]);
const ySqDiv=apply('mod_eq_zero_dvd',[M2,w],[mtrans(M2,w,rhsY(y,q0),0,yAt2,ySqZero)]);
lemma('pell_ysq_dvd',[a,d,m,x,y,z,w],[F(m,x,y),F(mul(m,y),z,w)],dvd(M2,w),readPow(y,p0,obtain(j0,sub(y,1,j0),use('sub_total',y,1),readPow(j0,q0,ySqDiv))));
const names=['pell_pair_total','power_total','pell_multiple_mod','pell_ysq_dvd'];lemma('scope_pell_multiple_mod_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_multiple_mod_gateway'),task=['pa',proof[1],'?']; console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
