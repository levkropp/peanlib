import '../tools/proofs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,cells} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {modEq as Mod} from '../tools/graphs.mjs'
import {mtrans,msym,changeM,sameMod} from '../tools/modular.mjs'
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

const u1=v('u1'),v1=v('v1'),param=eq(mul(a,a),add(d,1));
const H1=apply('pell_pair_at_succ',[a,d,n,x,y,u1,v1]),H2=apply('pell_pair_at_succ',[a,d,s(n),u1,v1,z,w]);
const l1=add(add(add(mul(x,mul(a,a)),mul(mul(d,y),a)),mul(mul(d,y),a)),add(mul(d,x),x));
const r1=add(mul(mul(2,x),mul(a,a)),mul(mul(mul(2,a),d),y));
const l2=add(add(mul(mul(2,x),a),mul(d,y)),add(mul(y,mul(a,a)),y));
const r2=add(mul(mul(2,x),a),mul(mul(2,y),mul(a,a)));
const comp1=rw(z,f(u1,v1),left(eq(w,g(u1,v1)),H2),rw(u1,f(x,y),left(eq(v1,g(x,y)),H1),rw(v1,g(x,y),right(eq(u1,f(x,y)),H1),via(l1,'ring',r1,rw(mul(a,a),add(d,1),'hyp'),'ring'))));
const comp2=rw(w,g(u1,v1),right(eq(z,f(u1,v1)),H2),rw(u1,f(x,y),left(eq(v1,g(x,y)),H1),rw(v1,g(x,y),right(eq(u1,f(x,y)),H1),via(l2,'ring',r2,rw(mul(a,a),add(d,1),'hyp'),'ring'))));
lemma('pell_pair_second',[a,d,n,x,y,u1,v1,z,w],[param,F(n,x,y),F(s(n),u1,v1),F(s(s(n)),z,w)],and(eq(add(z,x),mul(mul(2,a),u1)),eq(add(w,y),mul(mul(2,a),v1))),both(comp1,comp2));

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
const oneEq=apply('pell_pair_at_succ',[a,d,0,1,0,x,y],[use('pell_pair_start',a,d),'hyp']);
const parityAt=n=>{const [X,Y]=vars('px py');return every([X,Y],imp(F(n,X,Y),MR(2,Y,n)))};
const parityZero=gens([x,y],intro(sameMod(2,y,0,right(eq(x,1),baseH))));
const parityOne=gens([x,y],intro(sameMod(2,y,1,via(g(1,0),right(eq(x,f(1,0)),oneEq),'ring'))));
const parityIH=invoke([ix,iy],[F(n,ix,iy)],MR(2,iy,n),[P,Q],['hyp'],left(parityAt(s(n))));
const paritySecond=apply('pell_pair_second',[a,d,n,P,Q,U,V,z,w]);
const evenOne=apply('dvd_mod_eq_zero_nat',[2,mul(mul(2,a),V)],[witness(mul(a,V),'ring')]);
const evenTwo=apply('dvd_zero_mod_eq_nat',[2,add(s(s(n)),n)],[witness(s(n),'ring')]);
const paritySum=mtrans(2,add(w,Q),0,add(s(s(n)),n),change(t=>MR(2,t,0),mul(mul(2,a),V),add(w,Q),sym(right(eq(add(z,P),mul(mul(2,a),U)),paritySecond)),evenOne),evenTwo);
const parityStep=gens([z,w],intro(peelAt(s(n),z,w,U,V,peelAt(n,U,V,P,Q,apply('nat_mod_eq_add_right_cancel',[2,w,s(s(n)),Q,n],[parityIH,paritySum])))));
function peelAt(k,z,w,u,v,body){const ps=[F(k,u,v),eq(z,f(u,v)),eq(w,g(u,v))];return obtainAll([u,v],conj(...ps),apply('pell_pair_peel',[a,d,k,z,w]),unpack(ps,'hyp',body))}
lemma('pell_y_mod_two_pair',[a,d],[param],all(n,and(parityAt(n),parityAt(s(n)))),induct(n,both(parityZero,parityOne),both(right(parityAt(n)),parityStep)));
const K=v('k');
lemma('pell_y_mod_two',[a,d],[param],all(n,parityAt(n)),gen(n,left(parityAt(s(n)),spec(K,and(parityAt(K),parityAt(s(K))),n,apply('pell_y_mod_two_pair',[a,d],['hyp'])))));
const G=(n,x,y)=>graph(baseB,ee,n,x,y),fp=(x,y)=>add(mul(x,baseB),mul(ee,y)),gp=(x,y)=>add(x,mul(y,baseB));
const modAB=MR(mm,a,baseB),paramB=eq(mul(baseB,baseB),add(ee,1));
const dMod=mCan(mm,d,ee,1,changeM(mm,add(d,1),add(ee,1),mul(a,a),mul(baseB,baseB),mmul(mm,a,baseB,a,baseB,'hyp','hyp'),'hyp','hyp'));
const bothAt=n=>{const [X,Y,U,V]=vars('X Y U V');return every([X,Y,U,V],impl(F(n,X,Y),G(n,U,V),and(MR(mm,X,U),MR(mm,Y,V))))};
const B0=apply('pell_pair_zero',[baseB,ee,z,w]);
const baseAB=both(mtrans(mm,x,1,z,sameMod(mm,x,1,left(eq(y,0),baseH)),sameMod(mm,1,z,sym(left(eq(w,0),B0)))),mtrans(mm,y,0,w,sameMod(mm,y,0,right(eq(x,1),baseH)),sameMod(mm,0,w,sym(right(eq(z,1),B0)))));
const [X1,Y1,Z1,W1]=vars('X1 Y1 Z1 W1');const IHAB=invoke([X1,Y1,Z1,W1],[F(n,X1,Y1),G(n,Z1,W1)],and(MR(mm,X1,Z1),MR(mm,Y1,W1)),[U,V,P,Q],['hyp','hyp'],'hyp');
const ABX=madd(mm,mul(U,a),mul(P,baseB),mul(d,V),mul(ee,Q),mmul(mm,U,P,a,baseB,left(MR(mm,V,Q),IHAB),'hyp'),mmul(mm,d,ee,V,Q,dMod,right(MR(mm,U,P),IHAB)));
const ABY=madd(mm,U,P,mul(V,a),mul(Q,baseB),left(MR(mm,V,Q),IHAB),mmul(mm,V,Q,a,baseB,right(MR(mm,U,P),IHAB),'hyp'));
const stepAB=both(changeM(mm,x,z,f(U,V),fp(P,Q),ABX,sym(),sym()),changeM(mm,y,w,g(U,V),gp(P,Q),ABY,sym(),sym()));
const peelB=(n,z,w,u,v,body)=>{const ps=[G(n,u,v),eq(z,fp(u,v)),eq(w,gp(u,v))];return obtainAll([u,v],conj(...ps),apply('pell_pair_peel',[baseB,ee,n,z,w]),unpack(ps,'hyp',body))};
lemma('pell_pair_modeq_parameter',[a,d,baseB,ee,mm],[param,paramB,modAB],all(n,bothAt(n)),induct(n,gens([x,y,z,w],intros(2,baseAB)),gens([x,y,z,w],intros(2,peel(x,y,U,V,peelB(n,z,w,P,Q,stepAB))))));
const names=['pell_pair_total','pell_mod_pred_pair','pell_y_mod_two','pell_pair_modeq_parameter'];lemma('scope_pell_modular_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_modular_gateway'),task=['pa',proof[1],'?']; console.log('claims',names.length,'bytes',JSON.stringify(proof).length);const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
