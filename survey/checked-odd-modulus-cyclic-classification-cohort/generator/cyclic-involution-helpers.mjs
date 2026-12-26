import '../tools/proofs.mjs'
import './prime-cyclic-orders-helpers.mjs'
import {Ord,positiveOrd,ordDvd,ordPer} from './prime-cyclic-orders-helpers.mjs'
import {Per,openPer,multPeriod} from './prime-cyclic-period-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,cancelMulLt,times,trans,notLt} from '../tools/order.mjs'
import {power as P,modEq as M,quotient as Q,remainder as R,coprime as C} from '../tools/graphs.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {iff,forward,reverse,pos,factor,dvdLE} from '../tools/divisibility.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {sumPower,zeroPower} from '../tools/power.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {readR,readQ,identity,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {selfDvd} from '../tools/euclid.mjs'
const [m,g,d,k,l,r,t,q,p,x,y,z,w,X,Y]=vars('mod base order exponent1 exponent2 remainder1 remainder2 quotient periodValue unit1 unit2 power1 power2 remPower1 remPower2')
const two=x=>mul(2,x)
const ltTwice=timesLt(r,d,2,2,'hyp',posSucc(1),refl(2));
const ltQ=cancelMulLt(q,2,d,changeMlt(q,d,r,ltTwice));
function changeMlt(q,d,r,h){return change(t=>lt(t,mul(2,d)),mul(r,2),mul(q,d),via(mul(2,r),'ring',mul(d,q),sym(),'ring'),change(t=>lt(mul(r,2),t),mul(d,2),mul(2,d),'ring',h))}
const qNonzero=intro(mp(eq(0,two(r)),ne(0,two(r),posMul(2,r,posSucc(1),'hyp')),via(mul(d,0),'ring',mul(d,q),congr(t,mul(d,t),0,q,sym()),'hyp')))
const qOne=eqLE(q,1,unsucc(q,1,ltQ),pos(q,qNonzero));
const half=via(mul(d,q),sym(),mul(d,1),congr(t,mul(d,t),q,1,qOne),'ring');
lemma('cyclic_half_unique',[d,r],[lt(0,d),lt(0,r),lt(r,d),dvd(d,two(r))],eq(two(r),d),factor(d,two(r),q,half));
const expEq=via(add(mul(d,q),r),sym(identity(k,d,q,r)),'ring');
const per=ordPer(m,g,d,d,'hyp',selfDvd(d));
const zPow=change(j=>P(g,j,z),k,add(r,mul(d,q)),expEq,'hyp');
const prodEq=samePower(g,add(r,mul(d,q)),z,mul(X,p),zPow,sumPower(g,r,mul(d,q),X,p,'hyp','hyp'))
const zMod=changeM(m,z,X,mul(X,p),mul(X,1),apply('nat_mod_eq_mul_left',[m,p,1,X]),sym(prodEq),'ring');
const red=readQ(k,d,q,openPer(m,g,mul(d,q),p,zMod,multPeriod(m,g,d,q,per)));
lemma('cyclic_order_reduce',[m,g,d,k,r,z,X],[Ord(m,g,d),R(k,d,r),P(g,k,z),P(g,r,X)],M(m,z,X),red);
const remL=remBound(k,d,r,positiveOrd(m,g,d),'hyp');
const remMod=mtrans(m,X,z,x,msym(m,z,X,apply('cyclic_order_reduce',[m,g,d,k,r,z,X])),'hyp');
const remNZ=intro(mp(M(m,x,1),'hyp',mtrans(m,x,X,1,msym(m,X,x,remMod),sameMod(m,X,1,zeroPower(g,X,change(t=>P(g,t,X),r,0,'hyp','hyp'))))));
const squareMod=mtrans(m,mul(X,X),mul(x,x),1,apply('nat_mod_eq_mul',[m,X,x,X,x],[remMod,remMod]),'hyp');
const perX=witness(mul(X,X),both(use('power_at_two',X),squareMod));
const perG=forward(Per(m,X,2),Per(m,g,mul(r,2)),apply('primitive_period_power',[m,g,r,X,2]),perX);
const div=change(t=>dvd(d,t),mul(r,2),two(r),'ring',ordDvd(m,g,d,mul(r,2),'hyp',perG))
const halfRem=apply('cyclic_half_unique',[d,r],[positiveOrd(m,g,d),pos(r,remNZ),remL,div])
lemma('cyclic_order_involution_half',[m,g,d,k,r,z,x],[Ord(m,g,d),R(k,d,r),P(g,k,z),M(m,z,x),M(m,mul(x,x),1),neg(M(m,x,1))],eq(two(r),d),readPower(g,r,X,halfRem))
const halfR=apply('cyclic_order_involution_half',[m,g,d,k,r,z,x]);const halfT=apply('cyclic_order_involution_half',[m,g,d,l,t,w,y]);
const rt=mp(eq(mul(r,2),mul(t,2)),use('mul_cancel_pos',r,t,1),via(two(r),'ring',d,halfR,two(t),sym(halfT),'ring')); // check exact cancellation lemma orientation
const zRed=apply('cyclic_order_reduce',[m,g,d,k,r,z,X]);const wRed=apply('cyclic_order_reduce',[m,g,d,l,t,w,Y]);
const same=samePower(g,r,X,Y,'hyp',change(j=>P(g,j,Y),t,r,sym(rt),'hyp'));
const full=mtrans(m,x,z,w,msym(m,z,x,'hyp'),mtrans(m,z,X,w,zRed,mtrans(m,X,Y,w,sameMod(m,X,Y,same),msym(m,w,Y,wRed))));
const conclusion=mtrans(m,x,w,y,full,'hyp');
lemma('cyclic_order_involution_unique',[m,g,d,k,l,z,w,x,y],[Ord(m,g,d),P(g,k,z),P(g,l,w),M(m,z,x),M(m,w,y),M(m,mul(x,x),1),M(m,mul(y,y),1),neg(M(m,x,1)),neg(M(m,y,1))],M(m,x,y),readR(k,d,r,readR(l,d,t,readPower(g,r,X,readPower(g,t,Y,conclusion)))))
