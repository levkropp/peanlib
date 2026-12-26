import '../tools/proofs.mjs';import '../tools/signed-codes.mjs';
import {v,vars,s,add,mul,eq,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {signedNormal as Norm,signedNormalize as NN} from '../tools/signed-codes.mjs'
export const ra=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],rm=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))],rn=a=>[a[1],a[0]],rs=(a,b)=>ra(a,rn(b)),rz=(a,b)=>eq(add(a[0],b[1]),add(a[1],b[0])),rq=a=>rm(a,a),nat=x=>[x,0];
const [x,y,z,t,u,w,j,k]=vars('x y z t u w j k');const X=[x,y],Y=[z,t],U=[u,w],V=[j,k];
export const zr=a=>'ring';export const zs=(a,b,h)=>apply('signed_eq_symm',[...a,...b],[h]);export const zt=(a,b,c,h,g)=>apply('signed_eq_trans',[...a,...b,...c],[h,g]);
lemma('cata_zadd',[x,y,z,t,u,w,j,k],[rz(X,Y),rz(U,V)],rz(ra(X,U),ra(Y,V)),via(add(add(x,t),add(u,k)),'ring',add(add(y,z),add(w,j)),rw(add(x,t),add(y,z),'hyp',rw(add(u,k),add(w,j),'hyp')),'ring'));
lemma('cata_zmul_left',[x,y,z,t,u,w],[rz(X,Y)],rz(rm(X,U),rm(Y,U)),via(add(mul(add(x,t),u),mul(add(y,z),w)),'ring',add(mul(add(y,z),u),mul(add(x,t),w)),rw(add(x,t),add(y,z),'hyp'),'ring'));
lemma('cata_zmul_comm',[x,y,u,w],[],rz(rm(X,U),rm(U,X)),'ring');
lemma('cata_zmul',[x,y,z,t,u,w,j,k],[rz(X,Y),rz(U,V)],rz(rm(X,U),rm(Y,V)),zt(rm(X,U),rm(Y,U),rm(Y,V),apply('cata_zmul_left',[...X,...Y,...U]),zt(rm(Y,U),rm(U,Y),rm(Y,V),use('cata_zmul_comm',...Y,...U),zt(rm(U,Y),rm(V,Y),rm(Y,V),apply('cata_zmul_left',[...U,...V,...Y]),use('cata_zmul_comm',...V,...Y)))));
lemma('cata_zneg',[x,y,z,t],[rz(X,Y)],rz(rn(X),rn(Y)),sym());
export const za=(a,b,c,d,h,g)=>apply('cata_zadd',[...a,...b,...c,...d],[h,g]);export const zm=(a,b,c,d,h,g)=>apply('cata_zmul',[...a,...b,...c,...d],[h,g]);export const zn=(a,b,h)=>apply('cata_zneg',[...a,...b],[h]);export const zsub=(a,b,c,d,h,g)=>za(a,b,rn(c),rn(d),h,zn(c,d,g));
// Simplification of raw coordinate terms by small kernel-checked PA equalities. Never gives the proof planner a giant ring expression merely to erase zeros.
for(const [tag,op,l,r,ans] of [['az',add,x,0,x],['za',add,0,x,x],['mz',mul,x,0,0],['zm',mul,0,x,0],['mo',mul,x,1,x],['om',mul,1,x,x]])lemma('cata_simp_'+tag,[x],[],eq(op(l,r),ans),'ring');
const ident=(a,b)=>a===b||(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((q,i)=>ident(q,b[i])));
function simplified(t){if(!Array.isArray(t))return t;const [op,a,b]=t;if(!['+','*'].includes(op))return t;const x=simplified(a),y=simplified(b);return op==='+'?(x===0?y:y===0?x:add(x,y)):(x===0||y===0?0:x===1?y:y===1?x:mul(x,y));}
function simpProof(t){if(!Array.isArray(t)||!['+','*'].includes(t[0]))return [t,'rfl'];const [op,a,b]=t,f=op==='+'?add:mul,[x,h]=simpProof(a),[y,g]=simpProof(b),r=f(x,y),out=simplified(t);let p='rfl',current=t;
 if(!ident(a,x)){const t=v('simpLeft');p=congr(t,f(t,b),a,x,h);current=f(x,b)}
 if(!ident(b,y)){const t=v('simpRight');const q=congr(t,f(x,t),b,y,g);p=ident(current,t)?q:via(current,p,q);current=r}
 if(!ident(r,out)){const tag=op==='+'?(x===0?'za':'az'):(x===0?'zm':y===0?'mz':x===1?'om':'mo'),q=use('cata_simp_'+tag,['za','zm','om'].includes(tag)?y:x);p=ident(t,r)?q:via(r,p,q)}
 return [out,p];}
export function simpeq(a,b,proof='ring'){const [x,h]=simpProof(a),[y,g]=simpProof(b);if(ident(a,x)&&ident(b,y))return proof;if(ident(a,x))return via(y,proof,sym(g));if(ident(b,y))return via(x,h,proof);return via(x,h,y,proof,sym(g));}
export const zp=(a,b,p='ring')=>simpeq(add(a[0],b[1]),add(a[1],b[0]),p);
export const zpair=(a,b,ha='rfl',hb='rfl')=>{const t=v('p'),q=v('q');return via(add(b[0],b[1]),congr(t,add(t,b[1]),a[0],b[0],ha),add(b[1],b[0]),'ring',congr(q,add(q,b[0]),b[1],a[1],sym(hb)))};
// An actual sign-normalized case lemma for the full recurrence determinant identity.
const [lp,ln,tp,tn,hp,hn,gp,gn,lq,lm,tq,tm,hq,hm,gq,gm]=vars('lp ln tp tn hp hn gp gn lq lm tq tm hq hm gq gm');const Pairs=[[lp,ln],[tp,tn],[hp,hn],[gp,gn]],Pnorm=[[lq,lm],[tq,tm],[hq,hm],[gq,gm]],params=Pairs.flat();
export const l1=(L,T,H,G)=>ra(rm(L,H),rm(T,G)),t1=(L,T,H,G)=>ra(rm(T,H),rm(ra(L,T),G));
const l2=(L,T,H,G)=>ra(rm(l1(L,T,H,G),H),rm(t1(L,T,H,G),G));
export const det=(L,T)=>rs(rs(rq(T),rm(L,T)),rq(L));
export const polyLeft=(L,T,H,G)=>rs(rq(l1(L,T,H,G)),rm(L,l2(L,T,H,G))),polyRight=(L,T,H,G)=>rm(det(L,T),rq(G));
const polyGoal=(ps)=>rz(polyLeft(...ps),polyRight(...ps));
function normCase(ps,i=0){if(i===4)return zp(polyLeft(...ps),polyRight(...ps));const [a,b]=ps[i],negPair=[0,b],posPair=[a,0],next=ps.slice();next[i]=negPair;const nn=normCase(next,i+1);next[i]=posPair;const pp=normCase(next,i+1);const normalSwap=via(mul(a,b),'ring','hyp');return cases(polyGoal(ps),eq(a,0),rw(a,0,'hyp',nn),have(eq(b,0),apply('signed_nonzero_negative_forces_zero_positive',[b,a],[normalSwap,'hyp']),rw(b,0,'hyp',pp)));}
lemma('cata_poly_norm',params,Pairs.map(p=>Norm(...p)),polyGoal(Pairs),normCase(Pairs));
// Lift pairwise equality through the exact polynomial expression tree.
const eA=(a,b)=>['+',a,b],eM=(a,b)=>['*',a,b],eN=a=>['-',a],eS=(a,b)=>eA(a,eN(b)),eQ=a=>eM(a,a),eDet=(l,t)=>eS(eS(eQ(t),eM(l,t)),eQ(l));const pL1=eA(eM(0,2),eM(1,3)),pT1=eA(eM(1,2),eM(eA(0,1),3)),pL2=eA(eM(pL1,2),eM(pT1,3)),pLeft=eS(eQ(pL1),eM(0,pL2)),pRight=eM(eDet(0,1),eQ(3));
function ev(e,ps){if(Number.isInteger(e))return ps[e];const [op,a,b]=e;return op==='+'?ra(ev(a,ps),ev(b,ps)):op==='*'?rm(ev(a,ps),ev(b,ps)):rn(ev(a,ps))}
function congExpr(e,ps,qs,hs){if(Number.isInteger(e))return hs[e];const [op,a,b]=e,A=ev(a,ps),B=ev(a,qs),d=congExpr(a,ps,qs,hs);if(op==='-')return zn(A,B,d);const C=ev(b,ps),D=ev(b,qs),g=congExpr(b,ps,qs,hs);return op==='+'?za(A,B,C,D,d,g):zm(A,B,C,D,d,g)}
const polys=(i=0)=>{if(i===4){const hs=Pairs.map((p,j)=>right(Norm(...Pnorm[j]))),l=polyLeft(...Pairs),r=polyRight(...Pairs),lq=polyLeft(...Pnorm),rq=polyRight(...Pnorm);return zt(l,lq,r,congExpr(pLeft,Pairs,Pnorm,hs),zt(lq,rq,r,apply('cata_poly_norm',Pnorm.flat(),Pairs.map((p,j)=>left(rz(p,Pnorm[j])))),zs(r,rq,congExpr(pRight,Pairs,Pnorm,hs))))}const p=Pairs[i],q=Pnorm[i];return obtainAll(q,NN(...p,...q),use('signed_normalize_total',...p),polys(i+1))};
lemma('cata_poly_general',params,[],polyGoal(Pairs),polys());
