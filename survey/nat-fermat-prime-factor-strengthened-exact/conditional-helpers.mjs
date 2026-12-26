import {helpers as first} from './helpers.mjs';import './prime-cyclic-powercong-helpers.mjs';import {entries,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,lemma,use,apply,both,left,right,intro,intros,gen,gens,mp,obtain,obtainAll,unpack,via,sym,congr,invoke,induct,spec,have,cases,witness,witnesses,absurd,rw,gap} from '../../tools/calculus.mjs';
import {power as P,modEq as M} from '../../tools/graphs.mjs';import {prime as Pr,divides as D} from '../../tools/sequence.mjs';import {refl,zero,weaken,strict,change,posSucc,posMul,eqLE} from '../../tools/order.mjs';import {powPos} from '../../tools/fact.mjs';import {factor} from '../../tools/divisibility.mjs';import {dividesThrough} from '../../tools/euclid.mjs';import {mulDivides} from '../../tools/scaling.mjs';import {readPower,samePower} from '../../tools/recursion.mjs';import {sumPower,nextPower,stepPower,setPower} from '../../tools/power.mjs';import {msym,mtrans} from '../../tools/modular.mjs';
const [p,x,y,j,n,b,d,v,u,z,t,w,k,rr]=vars('fer2P fer2X fer2Y fer2J fer2N fer2B fer2D fer2V fer2U fer2Z fer2T fer2W fer2K fer2R');
const X=mul(x,x),X4=mul(X,X),Y=mul(x,j),Y2=mul(Y,Y),C=mul(2,X4),L=add(Y2,C),R=add(2,C);
const eqAlg=via(add(mul(X,mul(j,j)),C),'ring',rw(X,add(1,j),sym()));
const dvdL=mulDivides(p,add(X4,1),X,'hyp');const mL=change(v=>M(p,v,0),mul(add(X4,1),X),L,sym(eqAlg),apply('dvd_mod_eq_zero_nat',[p,mul(add(X4,1),X)],[dvdL]));
const dvdR=mulDivides(p,add(X4,1),2,'hyp');const mR=change(v=>M(p,v,0),mul(add(X4,1),2),R,'ring',apply('dvd_mod_eq_zero_nat',[p,mul(add(X4,1),2)],[dvdR]));
// Transitivity uses L~0 and 0~R, not L~R as an intermediate.
const root2=apply('nat_mod_eq_add_right_cancel_prime',[p,Y2,2,C],[mtrans(p,L,0,R,mL,msym(p,R,0,mR))]);
lemma('scope_fer_square_root_two',[p,x],[lt(0,x),D(p,add(X4,1))],ex(y,M(p,mul(y,y),2)),gap(j,1,X,witness(Y,root2),posMul(x,x)));
const bPos=powPos(2,n,b,posSucc(1));const twoDivV=apply('power_dvd_of_le',[2,1,b,2,v],[bPos,use('power_at_one',2),'hyp']);
// A prime equal to two would divide both an even power of two and its successor.
// More directly use the already PA-proved primality of two to refute 2=1.
import {nonunit} from '../../tools/prime.mjs';
const pNot2=intro(mp(eq(2,1),nonunit(2,refl(2)),apply('dvd_one',[2],[apply('dvd_remove_left',[2,v,1],[twoDivV,change(t=>D(t,add(v,1)),p,2,'hyp','hyp')])])));
lemma('scope_fer_two_odd_prime',[p,n,b,v],[P(2,n,b),P(2,b,v),D(p,add(v,1))],neg(eq(p,2)),pNot2);
const b4=mul(mul(d,2),2),exp4=add(add(d,d),add(d,d));const expNeq=via(add(2,j),'ring','hyp');
const pB=setPower(2,s(s(j)),n,b4,expNeq,stepPower(2,s(j),mul(d,2),stepPower(2,j,d)));
const eqB=samePower(2,n,b,b4,'hyp',pB);
const sq=mul(x,x),four=mul(sq,sq),pSq=sumPower(2,d,d,x,x),pFour=sumPower(2,add(d,d),add(d,d),sq,sq,pSq,pSq);
const fExp=via(b4,'ring',sym(eqB));const pV=setPower(2,exp4,b,four,fExp,pFour),eqV=samePower(2,b,v,four,'hyp',pV);
const dvFour=change(t=>D(p,add(t,1)),v,four,eqV,'hyp');const rootExists=apply('scope_fer_square_root_two',[p,x],[powPos(2,d,x,posSucc(1)),dvFour]);
const powerCong=(p,a,b,k,x,y,h,pf,qf)=>{const [i,j,t]=vars('congI congJ congT');return invoke([i,j],[P(a,k,i),P(b,k,j)],M(p,i,j),[x,y],[pf,qf],spec(t,every([i,j],impl(P(a,t,i),P(b,t,j),M(p,i,j))),k,apply('odd_double_power_cong',[p,a,b],[h])))};
const [pi,pj]=vars('powI powJ');const pY=use('power_at_two',y);const pYB=invoke([pi,pj],[P(mul(y,y),pi,pj)],P(y,mul(2,pi),pj),[b,u],['hyp'],apply('power_mul_exponents',[y,2,mul(y,y)],[pY]));
const pY2B=setPower(y,mul(2,b),mul(b,2),u,'ring',pYB);const congUV=powerCong(p,mul(y,y),2,b,u,v,'hyp','hyp','hyp');
const dvdU=apply('mod_eq_zero_dvd',[p,add(u,1)],[mtrans(p,add(u,1),add(v,1),0,apply('nat_mod_eq_add_right',[p,u,v,1],[congUV]),apply('dvd_mod_eq_zero_nat',[p,add(v,1)]))]);
const F=id=>{let r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};
const [aa,nn,pp,bb,xx,zz,kk]=vars('premiseA premiseN premiseP premiseB premiseX premiseZ premiseK');
const applyFirst=invoke([aa,nn,pp,bb,xx,zz],[Pr(pp),neg(eq(pp,2)),P(2,nn,bb),P(aa,bb,xx),D(pp,add(xx,1)),P(2,s(nn),zz)],ex(kk,eq(pp,add(mul(kk,zz),1))),[y,s(n),p,mul(b,2),u,z],['hyp',apply('scope_fer_two_odd_prime',[p,n,b,v]),stepPower(2,n,b),pY2B,dvdU,'hyp'],right(F('power_total')));
const hs=[lt(1,n),Pr(p),P(2,n,b),P(2,b,v),D(p,add(v,1)),P(2,s(s(n)),z)];
const goal=every([n,p,b,v,z],impl(...hs,ex(k,eq(p,add(mul(k,z),1)))));
const body=gap(j,2,n,readPower(2,j,d,readPower(2,d,x,obtain(y,M(p,mul(y,y),2),rootExists,readPower(mul(y,y),b,u,applyFirst)))));
lemma('scope_fermat_strengthened_conditional',[],[F('scope_fer_factor_bundle')],goal,gens([n,p,b,v,z],intros(hs.length,body)));
export const helpers=[...entries].map(([id,r])=>[id,r.formula,r.script]);


