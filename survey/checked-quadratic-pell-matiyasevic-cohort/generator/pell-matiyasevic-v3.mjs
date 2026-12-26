import '../tools/proofs.mjs'
import './pell-index-classifier-v3-defs.mjs'
import './pell-dvd-square-v3-defs.mjs'
import './pell-solution-complete-v3-defs.mjs'
import './pell-modular-v3-defs.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,cells,divides as dvd,either} from '../tools/sequence.mjs'
import {modEq as M,coprime as C,division as Div} from '../tools/graphs.mjs'
import {mtrans,msym,changeM,sameMod} from '../tools/modular.mjs'
import {readR} from '../tools/mod-order.mjs'
import {pos,forward,reverse,dvdLE} from '../tools/divisibility.mjs'
import {dividesThrough} from '../tools/euclid.mjs'
import {flipC} from '../tools/coprime.mjs'
import {cProduct} from '../tools/totient-period.mjs'
import {factorLeft,factorRight} from '../tools/scaling.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
// Deduplicate only exactly identical PA formula bytes. Proof scripts still
// checked from scratch, no external or trusted theorem imports.
const aliases=new Map()
for(const [k,r] of entries) if(/^(ds|co|mo)_pell_/.test(k)){
 const orig=k.slice(3),base=entries.get(orig)
 if(base){if(JSON.stringify(base.formula)!==JSON.stringify(r.formula))throw Error('duplicate formula mismatch '+k);aliases.set(k,orig)}
}
function remap(t){if(!Array.isArray(t))return t;if(t[0]==='use'&&aliases.has(t[1]))return [t[0],aliases.get(t[1]),...t.slice(2).map(remap)];return t.map(remap)}
for(const [,r] of entries)r.script=remap(r.script)
const sq=t=>mul(t,t),par=(a,d)=>eq(sq(a),add(d,1)),Inv=(d,x,y)=>eq(sq(x),add(mul(d,sq(y)),1));
function F(a,d,n,x,y){const [A,B,C,D,I,X,Y]=vars('codeX strideX codeY strideY index xValue yValue'),Xc=cells(A,B),Yc=cells(C,D),f=(x,y)=>add(mul(x,a),mul(d,y)),g=(x,y)=>add(x,mul(y,a));return exists([A,B,C,D],conj(Xc(0,1),Yc(0,0),every([I,X,Y],impl(lt(I,n),Xc(I,X),Yc(I,Y),and(Xc(s(I),f(X,Y)),Yc(s(I),g(X,Y))))),Xc(n,x),Yc(n,y)))}
const getPair=(a,d,n,x,y,body)=>obtainAll([x,y],F(a,d,n,x,y),use('pell_pair_total',a,d,n),body)
const unary=(name,a,d,n,x,y,result,parameter=[],pf='hyp')=>{const [I,X,Y]=vars('I X Y');return invoke([I,X,Y],[F(a,d,I,X,Y)],result(I,X,Y),[n,x,y],[pf],apply(name,[a,d],parameter))}
const yBound=(a,d,n,x,y,pa='hyp',pf='hyp')=>unary('pell_y_ge_n',a,d,n,x,y,(i,x,y)=>le(i,y),[pa],pf)
const xPos=(a,d,n,x,y,pa='hyp',pf='hyp')=>unary('pell_x_positive',a,d,n,x,y,(i,x,y)=>lt(0,x),[pa],pf)
const normAt=(a,d,n,x,y,pr='hyp',pf='hyp')=>unary('pell_pair_norm_invariant',a,d,n,x,y,(i,x,y)=>Inv(d,x,y),[pr],pf)
const copAt=(a,d,n,x,y,pr='hyp',pf='hyp')=>unary('ds_pell_pair_coprime',a,d,n,x,y,(i,x,y)=>C(x,y),[pr],pf)
const modY=(a,d,m,n,x,y,baseEq,pr,pf='hyp')=>{const [I,X,Y]=vars('I X Y');return right(M(m,x,1),invoke([I,X,Y],[F(a,d,I,X,Y)],and(M(m,X,1),M(m,Y,I)),[n,x,y],[pf],apply('mo_pell_mod_pred_pair',[a,d,m],[baseEq,pr])))}
const modTwo=(a,d,n,x,y,pr,pf='hyp')=>unary('mo_pell_y_mod_two',a,d,n,x,y,(i,x,y)=>M(2,y,i),[pr],pf)
const modParam=(a,d,b,e,m,n,x,y,z,t,pr,prB,ab,pf='hyp',qf='hyp')=>{const [I,X,Y,Z,T]=vars('I X Y Z T');return invoke([I,X,Y,Z,T],[F(a,d,I,X,Y),F(b,e,I,Z,T)],and(M(m,X,Z),M(m,Y,T)),[n,x,y,z,t],[pf,qf],apply('mo_pell_pair_modeq_parameter',[a,d,b,e,m],[pr,prB,ab]))}
const modZero=(m,a,p)=>forward(M(m,a,0),dvd(m,a),use('nat_mod_eq_zero_iff_dvd',m,a),p)
const transfer=(m,k,a,b,d,p)=>apply('nat_mod_eq_of_dvd',[m,k,a,b],[d,p])
const mmul=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_mul',[m,a,b,c,d],[p,q]),madd=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_add',[m,a,b,c,d],[p,q]),mref=(m,x)=>use('nat_mod_eq_refl',m,x)
const readComplete=(a,d,x,y,i,body,ha='hyp',pr='hyp',norm='hyp')=>{const [X,Y]=vars('X Y');return obtain(i,F(a,d,i,x,y),invoke([Y,X],[Inv(d,X,Y)],ex(i,F(a,d,i,X,Y)),[y,x],[norm],apply('co_pell_solution_complete',[a,d],[ha,pr])),body)}
// Bounded CRT: positive u, y, coprime u and 4*y; returns b>1 below twice u*(4*y).
const [u0,y0,a0,h0,q0,rr,qq,b0]=vars('u y residue predecessor inverse rem quotient b');
const mm=mul(4,y0),LL=mul(u0,mm),rawCoef=add(1,mul(h0,a0)),rawB=add(a0,mul(mul(u0,q0),rawCoef)),newB=add(rr,LL);
const crtConj=b=>conj(lt(1,b),lt(b,mul(2,LL)),M(u0,b,a0),M(mm,b,1));
const posMM=posMul(4,y0,posSucc(3),'hyp'),posL=posMul(u0,mm,'hyp',posMM);
const oneLtM=trans(2,mul(4,1),mm,witness(2),times(4,4,1,y0,refl(4),'hyp'));
const oneLtL=trans(2,mm,LL,oneLtM,convert(mm,LL,mul(1,mm),LL,times(1,u0,mm,mm,'hyp',refl(mm))));
const rawModU=witnesses([0,mul(q0,rawCoef)]);
const coefMod=change(t=>M(mm,t,1),add(mul(mm,a0),1),add(a0,rawCoef),rw(mm,s(h0),'hyp'),use('nat_mod_eq_modulus_mul_add',mm,a0,1));
const rawModM=mtrans(mm,rawB,add(a0,rawCoef),1,madd(mm,a0,a0,mul(mul(u0,q0),rawCoef),rawCoef,mref(mm,a0),changeM(mm,mul(mul(u0,q0),rawCoef),rawCoef,mul(mul(u0,q0),rawCoef),mul(1,rawCoef),mmul(mm,mul(u0,q0),1,rawCoef,rawCoef,'hyp',mref(mm,rawCoef)))),coefMod);
const remMod=witnesses([0,qq],via(rawB,'ring',add(mul(LL,qq),rr),sym(),'ring'));
const newRem=witnesses([0,1]);
const newOld=mtrans(LL,newB,rr,rawB,newRem,msym(LL,rawB,rr,remMod));
const newModU=mtrans(u0,newB,rawB,a0,transfer(u0,LL,newB,rawB,witness(mm),newOld),rawModU);
const newModM=mtrans(mm,newB,rawB,1,transfer(mm,LL,newB,rawB,witness(u0),newOld),rawModM);
const newBound=change(t=>lt(newB,t),add(LL,LL),mul(2,LL),'ring',plusLt(rr,LL,LL,LL,'hyp',refl(LL)));
const newPos=ltLe(1,LL,newB,oneLtL,witness(rr));
const crtDivide=obtainAll([qq,rr],Div(rawB,LL,qq,rr),apply('division_total',[rawB,LL],[posL]),unpack([lt(rr,LL),eq(add(mul(LL,qq),rr),rawB)],'hyp',witness(newB,pack(newPos,newBound,newModU,newModM))));
const crtInv=obtain(q0,M(mm,mul(u0,q0),1),apply('bezout_mod',[u0,mm,1],[apply('gcd_one_of_coprime',[u0,mm],['hyp']),posMM]),obtain(h0,eq(mm,s(h0)),posPred(mm,posMM),crtDivide));
lemma('mat_crt_bounded',[u0,y0,a0],[lt(0,u0),lt(0,y0),C(u0,mm)],ex(b0,crtConj(b0)),crtInv);
// Forward witness facts for k>0; m=2*k*y and inner graph k*y.
const [a,d,k,x,y,hx,hy,u,vv]=vars('a d k x y hx hy u v');
const m=mul(2,mul(k,y)),j=mul(k,y),m4=mul(4,y);
const hky=yBound(a,d,k,x,y),hyPos=ltLe(0,k,y,'hyp',hky),hjPos=posMul(k,y,'hyp',hyPos),hmPos=posMul(2,j,posSucc(1),hjPos);
const hvPos=ltLe(0,m,vv,hmPos,yBound(a,d,m,u,vv));
const huPos=xPos(a,d,m,u,vv);
const ySqInner=apply('ds_pell_ysq_dvd',[a,d,k,x,y,hx,hy],['hyp','hyp']);
const innerDvd=reverse(dvd(hy,vv),dvd(j,m),apply('ds_pell_y_dvd_iff',[a,d,j,m,hx,hy,u,vv],['hyp','hyp','hyp','hyp']),witness(2));
const ysqV=dividesThrough(sq(y),hy,vv,ySqInner,innerDvd);
const twoV=modZero(2,vv,mtrans(2,vv,m,0,modTwo(a,d,m,u,vv,'hyp'),witnesses([0,j])));
const yV=dividesThrough(y,sq(y),vv,factorLeft(y,y),ysqV);
const copUV=copAt(a,d,m,u,vv,'hyp'),copU2=apply('nat_coprime_of_dvd_right',[u,2,vv],[twoV,copUV]),copUY=apply('nat_coprime_of_dvd_right',[u,y,vv],[yV,copUV]);
const cop2U=flipC(u,2,copU2),copYU=flipC(u,y,copUY);
const cop4U=change(t=>C(t,u),mul(2,2),4,'ring',cProduct(2,2,u,cop2U,cop2U));
const copU4Y=flipC(m4,u,cProduct(4,y,u,cop4U,copYU));
const mainGoal=conj(le(k,y),lt(0,y),lt(0,u),lt(0,vv),dvd(sq(y),vv),C(u,m4),Inv(d,x,y),Inv(d,u,vv));
lemma('mat_forward_main',[a,d,k,x,y,hx,hy,u,vv],[lt(1,a),par(a,d),lt(0,k),F(a,d,k,x,y),F(a,d,j,hx,hy),F(a,d,m,u,vv)],mainGoal,pack(hky,hyPos,huPos,hvPos,ysqV,copU4Y,normAt(a,d,k,x,y,'hyp'),normAt(a,d,m,u,vv,'hyp')));
// Transfer b≡1 modulo4y into the index congruence via b-1.
const [cb,ce,ci,cs,ct,cm,cp]=vars('b e index s t modulus predecessor');
const predCong=apply('nat_mod_eq_add_right_cancel_prime',[cm,cp,0,1],[changeM(cm,add(cp,1),add(0,1),cb,1,'hyp',rw(cb,s(cp),'hyp'),'ring')]);
const predDvd=modZero(cm,cp,predCong);
const indexCong=transfer(cm,cp,ct,ci,predDvd,modY(cb,ce,cp,ci,cs,ct,via(s(cp),'hyp','ring'),'hyp'));
lemma('mat_index_congruence',[cb,ce,ci,cs,ct,cm],[lt(1,cb),par(cb,ce),F(cb,ce,ci,cs,ct),M(cm,cb,1)],M(cm,ct,ci),obtain(cp,eq(cb,s(cp)),posPred(cb,leLt(0,1,cb,zero(1),'hyp')),indexCong));
const [bb,ee,ss,tt]=vars('b e s t');
const crossPair=modParam(bb,ee,a,d,u,k,ss,tt,x,y,'hyp','hyp','hyp');
lemma('mat_forward_cross',[a,d,k,x,y,u,bb,ee,ss,tt],[lt(1,bb),par(a,d),par(bb,ee),F(a,d,k,x,y),F(bb,ee,k,ss,tt),M(m4,bb,1),M(u,bb,a)],conj(Inv(ee,ss,tt),M(u,ss,x),M(m4,tt,k)),pack(normAt(bb,ee,k,ss,tt,'hyp'),left(M(u,tt,y),crossPair),apply('mat_index_congruence',[bb,ee,k,ss,tt,m4],['hyp','hyp','hyp','hyp'])));
// Backward: obtain the actual three indices from certified Pell completeness.
const [ii,nn,jj,xj,yj,ydQ]=vars('i n j xj yj quotient');
const monoY=(a,d,i,n,x,y,z,w,less,pf='hyp',qf='hyp')=>{const [I,N,X,Y,Z,W]=vars('I N X Y Z W');return right(lt(x,z),invoke([N,I,X,Y,Z,W],[lt(I,N),F(a,d,I,X,Y),F(a,d,N,Z,W)],and(lt(X,Z),lt(Y,W)),[n,i,x,y,z,w],[less,pf,qf],apply('pell_pair_monotone',[a,d],['hyp'])))};
const yZero=right(eq(x,1),apply('pell_pair_zero',[a,d,x,y],[change(t=>F(a,d,t,x,y),ii,0,'hyp','hyp')]));
const kZero=apply('rp_zero_equal',[k],[change(t=>le(k,t),y,0,yZero,'hyp')]);
const zeroIndexGraph=change(t=>F(a,d,t,x,y),ii,k,via(0,'hyp',sym(kZero)),'hyp');
const iPos=pos(ii,'hyp'),yiBound=yBound(a,d,ii,x,y),yiPos=ltLe(0,ii,y,iPos,yiBound);
const vvNZ=intro(conflict(0,vv,'hyp',fromEq(vv,0,'hyp')));
const yDvdV=dividesThrough(y,sq(y),vv,factorLeft(y,y),'hyp');
const yLeV=dvdLE(y,vv,yDvdV,vvNZ);
const iLeN=notLt(nn,ii,intro(conflict(vv,y,monoY(a,d,nn,ii,u,vv,x,y,'hyp'),yLeV)));
const yDvdN=apply('ds_pell_dvd_of_ysq',[a,d,ii,nn,x,y,u,vv],['hyp','hyp','hyp','hyp','hyp']);
const fourN=mul(4,nn),fourY=mul(4,y),fourDvd=obtain(ydQ,eq(mul(y,ydQ),nn),yDvdN,witness(ydQ,rw(nn,mul(y,ydQ),sym())));
const jK=mtrans(fourY,jj,tt,k,msym(fourY,tt,jj,apply('mat_index_congruence',[bb,ee,jj,ss,tt,fourY],['hyp','hyp','hyp','hyp'])),'hyp');
const xComp=left(M(u,tt,yj),modParam(bb,ee,a,d,u,jj,ss,tt,xj,yj,'hyp','hyp','hyp'));
const xJI=mtrans(u,xj,ss,x,msym(u,ss,xj,xComp),'hyp');
const class1=M(fourN,jj,ii),class2=M(fourN,add(jj,ii),0);
const classifier=apply('pell_residue_index_classifier',[a,d,nn,ii,jj,x,y,xj,yj,u,vv],['hyp','hyp',iPos,iLeN,xJI,'hyp','hyp','hyp']);
const ki=add(k,ii),kiPos=ltLe(0,ii,ki,iPos,witness(k)),m4pos=posMul(4,y,posSucc(3),yiPos);
const twoYlt=change(t=>lt(t,fourY),mul(2,y),add(y,y),'ring',timesLt(2,4,y,y,witness(1),yiPos,refl(y)));
const kiSmall=leLt(ki,add(y,y),fourY,plus(k,y,ii,y,'hyp',yiBound),twoYlt);
const iSmall=leLt(ii,ki,fourY,witness(k),kiSmall),kSmall=leLt(k,ki,fourY,witness(ii),kiSmall);
const negCase=mp(neg(class1),classifier,'hyp');
const secondTransfer=transfer(fourY,fourN,add(jj,ii),0,fourDvd,negCase);
const kjPlus=apply('nat_mod_eq_add_right',[fourY,k,jj,ii],[msym(fourY,jj,k,jK)]);
const kiMod0=mtrans(fourY,ki,add(jj,ii),0,kjPlus,secondTransfer);
const kiZero=apply('nat_mod_eq_eq_of_lt_of_lt',[fourY,ki,0],[kiMod0,kiSmall,m4pos]);
const firstCase=['dne',intro(conflict(0,ki,kiPos,fromEq(ki,0,kiZero)))];
const jiSmall=transfer(fourY,fourN,jj,ii,fourDvd,firstCase);
const ikMod=mtrans(fourY,ii,jj,k,msym(fourY,jj,ii,jiSmall),jK);
const iEqK=apply('nat_mod_eq_eq_of_lt_of_lt',[fourY,ii,k],[ikMod,iSmall,kSmall]);
const posIndexGraph=getPair(a,d,jj,xj,yj,change(t=>F(a,d,t,x,y),ii,k,iEqK,'hyp'));
const matBack=readComplete(a,d,x,y,ii,readComplete(a,d,u,vv,nn,readComplete(bb,ee,ss,tt,jj,cases(F(a,d,k,x,y),eq(ii,0),zeroIndexGraph,posIndexGraph))));
lemma('mat_backward_graph',[a,d,k,x,y,u,vv,bb,ee,ss,tt],[lt(1,a),par(a,d),le(k,y),Inv(d,x,y),Inv(d,u,vv),Inv(ee,ss,tt),lt(1,bb),par(bb,ee),M(fourY,bb,1),M(u,bb,a),lt(0,vv),dvd(sq(y),vv),M(u,ss,x),M(fourY,tt,k)],F(a,d,k,x,y),matBack);
const names=['pell_pair_total','pell_pair_zero','pell_y_ge_n','mat_crt_bounded','mat_forward_main','mat_forward_cross','mat_backward_graph'];
lemma('scope_pell_matiyasevic_gateway',[],[],conj(...names.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(k=>use(k))));
const proof=request('scope_pell_matiyasevic_gateway'),task=['pa',proof[1],'?'];console.log('claims',names.length,'bytes',JSON.stringify(proof).length,'merged aliases',aliases.size);
const worker=prover([]);try{const t=Date.now(),r=await worker.verify(task,proof,{receiptMode:'legacy'});if(!r.ok){console.log(JSON.stringify(r.trial.issues.map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))));process.exitCode=1}else{saveResult(r,resolve(process.argv[2]));console.log('checked',Date.now()-t,'ms',r.evidence.verification.producerCommand,r.evidence.peanis)}}finally{await worker.close()}
