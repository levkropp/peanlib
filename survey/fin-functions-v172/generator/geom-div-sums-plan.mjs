import fs from 'node:fs';import 'file:///C:/Users/Med/peanlib/tools/proofs.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,lemma,use,apply,both,pack,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,via,sym,rw,congr,invoke,induct,spec,have,cases,witness,witnesses,absurd,request} from 'file:///C:/Users/Med/peanlib/tools/calculus.mjs';
import {refl,zero,change,posSucc,ne,conflict,plus,posMul,posPred,succLe,trans,times,ltLe,convert,unsucc,eqLE,cancel,fromEq,weaken} from 'file:///C:/Users/Med/peanlib/tools/order.mjs';
import {power as P,sub as Sub,quotient as Q} from 'file:///C:/Users/Med/peanlib/tools/graphs.mjs';
import {sum,summation,peel,uniqueSum} from 'file:///C:/Users/Med/peanlib/tools/sums.mjs';
import {readPower,samePower} from 'file:///C:/Users/Med/peanlib/tools/recursion.mjs';
import {zeroPower,nextPower} from 'file:///C:/Users/Med/peanlib/tools/power.mjs';
import {powPos} from 'file:///C:/Users/Med/peanlib/tools/fact.mjs';
import {subEq,subZero} from 'file:///C:/Users/Med/peanlib/tools/truncated.mjs';
import {addCan,addRightCan,pos} from 'file:///C:/Users/Med/peanlib/tools/divisibility.mjs';
import {readQ} from 'file:///C:/Users/Med/peanlib/tools/mod-order.mjs';
import {lowerQ,toQuot} from 'file:///C:/Users/Med/peanlib/tools/division.mjs';
const [a,b,d,n,k,z,p,q,r,u,w,h,t,X,Y,Z,U,W,V,i,j,q0,q1,p0,p1,x0,y0,x1,y1,R0,R1]=vars('geoA geoB geoD geoN geoK geoZ geoP geoQ geoR geoU geoW geoH geoT geoX geoY geoZZ geoUU geoWW geoVV geoI geoJ geoQ0 geoQ1 geoP0 geoP1 geoX0 geoY0 geoX1 geoY1 geoR0 geoR1');
const cg=(f,a,b,d)=>{const w=v('geoCongrVar');return congr(w,f(w),a,b,d)};
const T=(a,b,i,x)=>ex(p, and(P(b,i,p),Q(a,p,x)));
const tTerm=(a,b)=>(i,x)=>T(a,b,i,x),tShift=(a,b)=>(i,x)=>T(a,b,s(i),x);
const F=(a,b,n,x)=>sum(tTerm(a,b),n,x),S=(a,b,n,x)=>sum(tShift(a,b),n,x);
const totalT=(a,b,i)=>readPower(b,i,p0,readQ(a,p0,q0,witness(q0,witness(p0,both('hyp','hyp')))));
const openT=(a,b,i,x,p,body,proof='hyp')=>obtain(p,and(P(b,i,p),Q(a,p,x)),proof,unpack([P(b,i,p),Q(a,p,x)],'hyp',body));
const sameT=(a,b,i,x,y,px='hyp',py='hyp')=>apply('geo_div_term_unique',[a,b,i,x,y],[px,py]);
lemma('geo_div_term_total',[a,b,i],[],ex(q0,T(a,b,i,q0)),totalT(a,b,i));
const eqp=samePower(b,i,p0,p1,'hyp','hyp');
const uq=apply('quotient_unique',[a,p0,x0,y0],['hyp',change(t=>Q(a,t,y0),p1,p0,sym(eqp),'hyp')]);
lemma('geo_div_term_unique',[a,b,i,x0,y0],[T(a,b,i,x0),T(a,b,i,y0)],eq(x0,y0),openT(a,b,i,x0,p0,openT(a,b,i,y0,p1,uq)));
summation('geo_div_full',[a,b],tTerm(a,b),i=>use('geo_div_term_total',a,b,i),(i,x,y)=>sameT(a,b,i,x,y));
summation('geo_div_shift',[a,b],tShift(a,b),i=>use('geo_div_term_total',a,b,s(i)),(i,x,y)=>sameT(a,b,s(i),x,y));
const peelF=(a,b,n,z,x,y,body,proof='hyp')=>peel('geo_div_full',[a,b],tTerm(a,b),n,z,x,y,body,proof);
const peelS=(a,b,n,z,x,y,body,proof='hyp')=>peel('geo_div_shift',[a,b],tShift(a,b),n,z,x,y,body,proof);
const zeroF=(a,b,x)=>apply('geo_div_full_zero',[a,b,x]),zeroS=(a,b,x)=>apply('geo_div_shift_zero',[a,b,x]);
const readT=(a,b,i,x,body)=>obtain(x,T(a,b,i,x),use('geo_div_term_total',a,b,i),body);
const qOne=apply('division_quotient',[a,1,a,0],[both(posSucc(0),'ring')]);
lemma('geo_div_term_zero',[a,b,q],[T(a,b,0,q)],eq(q,a),openT(a,b,0,q,p0,apply('quotient_unique',[a,1,q,a],[change(t=>Q(a,t,q),p0,1,zeroPower(b,p0),'hyp'),qOne])));
const pNext=nextPower(b,n,p0,p1,'hyp','hyp');
const qlow=lowerQ(a,p1,q1,'hyp');
const mulLow=convert(mul(p0,mul(b,q1)),a,mul(p1,q1),a,qlow,via(mul(mul(p0,b),q1),'ring',cg(t=>mul(t,q1),mul(p0,b),p1,sym(pNext))),'ring');
const posP=powPos(b,n,p0,'hyp');
lemma('geo_div_term_step_le',[a,b,n,q0,q1],[lt(0,b),T(a,b,n,q0),T(a,b,s(n),q1)],le(mul(b,q1),q0),openT(a,b,n,q0,p0,openT(a,b,s(n),q1,p1,toQuot(a,p0,q0,mul(b,q1),mulLow,posP,'hyp'))));
// Main invariant with predecessor d and b=d+1. Every graph is an actual finite beta fold.
const inv=n=>every([X,Y],impl(F(a,b,s(n),X),T(a,b,n,Y),le(add(mul(d,X),Y),mul(a,b))));
const zTerm=(a,b,q)=>apply('geo_div_term_zero',[a,b,q]);
const baseEq=via(mul(a,s(d)),'ring',cg(t=>mul(a,t),s(d),b,sym()));
const base=gens([X,Y],intros(2,peelF(a,b,0,X,u,w,
  rw(X,add(u,w),'hyp',rw(u,0,zeroF(a,b,u),rw(w,a,zTerm(a,b,w),rw(Y,a,zTerm(a,b,Y),fromEq(add(mul(d,add(0,a)),a),mul(a,b),baseEq))))))));
const prev=invoke([U,W],[F(a,b,s(n),U),T(a,b,n,W)],le(add(mul(d,U),W),mul(a,b)),[u,q0]);
const nextLE=apply('geo_div_term_step_le',[a,b,n,q0,w],[change(t=>lt(0,t),s(d),b,sym(),posSucc(d)),'hyp','hyp']);
const bothLE=plus(mul(d,u),mul(d,u),mul(b,w),q0,refl(mul(d,u)),nextLE);
const end=trans(add(mul(d,X),Y),add(mul(d,u),mul(b,w)),mul(a,b),fromEq(add(mul(d,X),Y),add(mul(d,u),mul(b,w)),
  via(add(mul(d,add(u,w)),Y),cg(t=>add(mul(d,t),Y),X,add(u,w),'hyp'),add(mul(d,add(u,w)),w),cg(t=>add(mul(d,add(u,w)),t),Y,w,sameT(a,b,s(n),Y,w)),add(mul(d,u),mul(s(d),w)),'ring',cg(t=>add(mul(d,u),mul(t,w)),s(d),b,sym()))),trans(add(mul(d,u),mul(b,w)),add(mul(d,u),q0),mul(a,b),bothLE,prev));
const step=gens([X,Y],intros(2,peelF(a,b,s(n),X,u,w,readT(a,b,n,q0,end))));
lemma('geo_div_invariant',[a,b,d],[eq(b,s(d))],all(n,inv(n)),induct(n,base,step));
const invariant=(a,b,d,n,z,q,be='hyp',f='hyp',t='hyp')=>{const [k0,x0,y0]=vars('giIndex giSum giTerm');return invoke([k0,x0,y0],[F(a,b,s(k0),x0),T(a,b,k0,y0)],le(add(mul(d,x0),y0),mul(a,b)),[n,z,q],[f,t],apply('geo_div_invariant',[a,b,d],[be]))};
const bEq=via(add(1,d),sym(subEq(b,1,d,pos(b,'hyp'))),'ring');
// unrestricted b=0 handled separately; subtraction RHS is exact representational graph
const hInv=invariant(a,b,d,n,z,q,bEq);
const qLe=trans(q,add(mul(d,z),q),mul(a,b),witness(mul(d,z),'ring'),hInv);
const rhsEq=subEq(mul(a,b),q,r,qLe);
const predBound=cancel(mul(d,z),r,q,convert(add(mul(d,z),q),add(r,q),add(mul(d,z),q),mul(a,b),hInv,'ring',via(add(q,r),sym(rhsEq),'ring')));
const zeroD=subZero(b,1,d,change(t=>le(t,1),0,b,sym(),zero(1)));
lemma('geo_div_pred_bound',[a,b,d,n,z,q,r],[Sub(b,1,d),F(a,b,s(n),z),T(a,b,n,q),Sub(mul(a,b),q,r)],le(mul(d,z),r),cases(le(mul(d,z),r),eq(b,0),rw(d,0,zeroD,convert(mul(0,z),r,0,r,zero(r))),predBound));
// General finite geometric quotient upper bound, including empty sum.
const totBound=n=>every([X,Y],impl(F(a,b,n,X),Q(mul(a,b),d,Y),le(X,Y)));
const wholeBase=gens([X,Y],intros(2,rw(X,0,zeroF(a,b,X),zero(Y))));
const inv2=invariant(a,b,d,n,X,q0);
const mulLe=trans(mul(d,X),add(mul(d,X),q0),mul(a,b),witness(q0,'ring'),inv2);
const wholeStep=gens([X,Y],intros(2,readT(a,b,n,q0,toQuot(mul(a,b),d,Y,X,mulLe,'hyp','hyp'))));
lemma('geo_div_full_bound',[a,b,d],[eq(b,s(d)),lt(0,d)],all(n,totBound(n)),induct(n,wholeBase,wholeStep));
// Shifted sum: the full sum of n+1 inputs is a + shifted n-input sum.
const shiftRel=n=>every([X,Y],impl(F(a,b,s(n),X),S(a,b,n,Y),eq(X,add(a,Y))));
const shiftBase=gens([X,Y],intros(2,peelF(a,b,0,X,u,w,rw(X,add(u,w),'hyp',rw(u,0,zeroF(a,b,u),rw(w,a,zTerm(a,b,w),rw(Y,0,zeroS(a,b,Y),'ring')))))));
const shiftIH=invoke([U,W],[F(a,b,s(n),U),S(a,b,n,W)],eq(U,add(a,W)),[u,r]);
const shiftStep=gens([X,Y],intros(2,peelF(a,b,s(n),X,u,w,peelS(a,b,n,Y,r,t,
  rw(X,add(u,w),'hyp',rw(Y,add(r,t),'hyp',rw(u,add(a,r),shiftIH,rw(w,t,sameT(a,b,s(n),w,t),'ring'))))))));
lemma('geo_div_shift_relation',[a,b],[],all(n,shiftRel(n)),induct(n,shiftBase,shiftStep));
const readF=(a,b,n,x,body)=>obtain(x,F(a,b,n,x),use('geo_div_full_total',a,b,n),body);
const shiftEq=invoke([k,X,Y],[F(a,b,s(k),X),S(a,b,k,Y)],eq(X,add(a,Y)),[n,u,z],['hyp','hyp'],use('geo_div_shift_relation',a,b));
const shiftInv=invariant(a,b,d,n,u,q0);
const shiftMul=trans(mul(d,u),add(mul(d,u),q0),mul(a,b),witness(q0,'ring'),shiftInv);
const shiftCancel=cancel(mul(d,z),a,mul(d,a),convert(add(mul(d,z),mul(d,a)),add(a,mul(d,a)),mul(d,u),mul(a,b),shiftMul,
 via(mul(d,add(a,z)),'ring',cg(t=>mul(d,t),add(a,z),u,sym(shiftEq))),via(mul(a,s(d)),cg(t=>mul(a,t),b,s(d),'hyp'),'ring')));
lemma('geo_div_shift_bound',[a,b,d,n,z,q],[eq(b,s(d)),lt(0,d),S(a,b,n,z),Q(a,d,q)],le(z,q),readF(a,b,s(n),u,readT(a,b,n,q0,toQuot(a,d,q,z,shiftCancel,'hyp','hyp'))));
const ids=['beta_append','geo_div_pred_bound','geo_div_full_bound','geo_div_shift_bound'];lemma('geo_div_bundle',[],[],conj(...ids.map(n=>entries.get(n).formula)),pack(...ids.map(n=>use(n))));
const proof=request('geo_div_bundle');fs.mkdirSync('.work/geom-div-sums-plan',{recursive:true});fs.writeFileSync('.work/geom-div-sums-plan/full-plan.json',JSON.stringify(proof));console.log('closed PA quotient geometric bounds bytes',JSON.stringify(proof).length);