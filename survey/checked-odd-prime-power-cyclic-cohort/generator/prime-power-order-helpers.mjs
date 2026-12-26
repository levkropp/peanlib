import '../tools/proofs.mjs'
import {Term,S,term,readS,peelS,sameS,sum1,sumPowerProp} from './prime-cyclic-flt-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,trans,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,prev} from '../tools/order.mjs'
import {power as P,choose as Ch,modEq as M,coprime as C} from '../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {iff,forward,reverse,pos,factor,dvdLE} from '../tools/divisibility.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {onePower,zeroPower,peelPower,stepPower,monoPow} from '../tools/power.mjs'
import {primeSplit,primeC,bound,nonzero,primeNz,nonunit} from '../tools/prime.mjs'
import {commonOne,selfDvd,dividesThrough} from '../tools/euclid.mjs'
import {cancelCoprime,factorLeft,factorRight} from '../tools/scaling.mjs'
import {powPos} from '../tools/fact.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [p,a,j,k,n,x,y,z,t,u,w,c,d,b,r,Q,R,T,U,V,F,i0,j0]=vars('p a j k n x y z t u w c d b r Q R T U V F i j');
const D=mul(mul(p,p),a);
const outTerm=(p,a,k,x,c,w,body)=>obtainAll([c,w],conj(Ch(p,k,c),P(a,k,w),eq(x,mul(c,w))),'hyp',unpack([Ch(p,k,c),P(a,k,w),eq(x,mul(c,w))],'hyp',body));
const term1=outTerm(p,a,1,x,c,w,via(mul(c,w),'hyp',mul(p,w),congr(t,mul(t,w),c,p,apply('nat_choose_one_right',[p,c])),congr(t,mul(p,t),w,a,samePower(a,1,w,a,'hyp',onePower(a)))));
lemma('lift_binom_term_one',[p,a,x],[Term(p,a,1,x)],eq(x,mul(p,a)),term1);
const pow2=apply('power_at_two',[a]);
const pow3=stepPower(a,2,mul(a,a),pow2);
const pow2dvd=apply('power_dvd_of_le',[a,2,k,mul(a,a),w],['hyp',pow2,'hyp']);
const interiorDvd=invoke([t],[Ch(p,k,t)],dvd(p,t),[c],['hyp'],apply('nat_prime_dvd_choose_self',[p,k],['hyp',nonzero(k,ltLe(0,2,k,posSucc(1),'hyp')),'hyp']));
const intermediate=factor(p,c,b,factor(mul(a,a),w,d,factor(p,a,r,
  witness(mul(mul(b,r),d),via(mul(mul(p,b),mul(mul(a,a),d)),
  via(mul(mul(p,b),mul(mul(a,mul(p,r)),d)),'ring',congr(t,mul(mul(p,b),mul(mul(a,t),d)),mul(p,r),a)), // replace below
  mul(c,mul(mul(a,a),d)),congr(t,mul(t,mul(mul(a,a),d)),mul(p,b),c),
  mul(c,w),congr(t,mul(c,t),mul(mul(a,a),d),w),sym()))),pow2dvd),interiorDvd);
const last=factor(mul(mul(a,a),a),w,d,factor(p,a,r,
  witness(mul(mul(mul(c,r),r),d),via(mul(c,mul(mul(mul(a,a),a),d)),
    via(mul(c,mul(mul(mul(mul(p,r),mul(p,r)),a),d)),'ring',mul(c,mul(mul(mul(a,mul(p,r)),a),d)),congr(t,mul(c,mul(mul(mul(t,mul(p,r)),a),d)),mul(p,r),a),congr(t,mul(c,mul(mul(mul(a,t),a),d)),mul(p,r),a)),
    mul(c,w),congr(t,mul(c,t),mul(mul(mul(a,a),a),d),w),sym()))),
  apply('power_dvd_of_le',[a,3,k,mul(mul(a,a),a),w],[change(f=>le(3,f),p,k,sym(),'hyp'),pow3,'hyp']));
const highTerm=outTerm(p,a,k,x,c,w,cases(dvd(D,x),eq(k,p),last,have(lt(k,p),strict(k,p),intermediate)));
lemma('lift_binom_high_term',[p,a,k,x],[Pr(p),le(3,p),dvd(p,a),le(2,k),le(k,p),Term(p,a,k,x)],dvd(D,x),highTerm);
const affine=(p,a,W)=>{const b=v('tail multiple');return ex(b,eq(W,add(add(1,mul(p,a)),mul(mul(mul(p,p),a),b))))};
const baseSum=peelS(p,a,1,x,y,z,witness(0,via(add(y,z),'hyp',add(1,z),congr(t,add(t,z),y,1,sum1(p,a,y)),add(1,mul(p,a)),congr(t,add(1,t),z,mul(p,a),apply('lift_binom_term_one',[p,a,z])),'ring')),change(f=>S(p,a,f,x),add(2,0),2,'ring','hyp'));
const prefixProp=(j)=>{const x=v('prefix result');return all(x,impl(le(add(2,j),s(p)),S(p,a,add(2,j),x),affine(p,a,x)))};
const basePrefix=gen(x,intros(2,baseSum));
const idx=add(2,j);
const lastDvd=apply('lift_binom_high_term',[p,a,idx,z],['hyp','hyp','hyp',witness(j,'ring'),unsucc(idx,p,change(f=>le(f,s(p)),add(2,s(j)),s(idx),'ring','hyp')),'hyp']);
const prevAff=invoke([u],[le(idx,s(p)),S(p,a,idx,u)],affine(p,a,u),[y],[trans(idx,s(idx),s(p),use('le_succ',idx),change(f=>le(f,s(p)),add(2,s(j)),s(idx),'ring','hyp')),'hyp']);
const stepAff=peelS(p,a,idx,x,y,z,obtain(b,eq(y,add(add(1,mul(p,a)),mul(D,b))),prevAff,factor(D,z,d,witness(add(b,d),via(add(y,z),'hyp',add(add(add(1,mul(p,a)),mul(D,b)),z),congr(t,add(t,z),y,add(add(1,mul(p,a)),mul(D,b))),add(add(add(1,mul(p,a)),mul(D,b)),mul(D,d)),congr(t,add(add(add(1,mul(p,a)),mul(D,b)),t),z,mul(D,d),sym()),'ring')),lastDvd)),change(f=>S(p,a,f,x),add(2,s(j)),s(idx),'ring','hyp'));
const stepPrefix=gen(x,intros(2,stepAff));
lemma('lift_binom_prefix',[p,a],[Pr(p),le(3,p),dvd(p,a)],all(j,prefixProp(j)),induct(j,basePrefix,stepPrefix));
const qExp=v('index');
const finalAff=gap(j,2,s(p),readS(p,a,s(p),y,have(P(s(a),p,y),invoke([u],[S(p,a,s(p),u)],P(s(a),p,u),[y],['hyp'],spec(qExp,all(V,imp(S(qExp,a,s(qExp),V),P(s(a),qExp,V))),p,use('scope_flt_sum_power',a))),have(eq(x,y),samePower(s(a),p,x,y),
  change(f=>affine(p,a,f),y,x,sym(),invoke([u],[le(add(2,j),s(p)),S(p,a,add(2,j),u)],affine(p,a,u),[y],[fromEq(add(2,j),s(p),'hyp'),change(f=>S(p,a,f,y),s(p),add(2,j),sym(),'hyp')],spec(qExp,prefixProp(qExp),j,apply('lift_binom_prefix',[p,a]))))))),ltLe(1,p,s(p),bound(p),use('le_succ',p)));
lemma('scope_one_add_prime_binomial_lift',[p,a,x],[Pr(p),le(3,p),dvd(p,a),P(s(a),p,x)],affine(p,a,x),finalAff);
import './prime-cyclic-orders-helpers.mjs'
import {Ord,ordPer,ordDvd} from './prime-cyclic-orders-helpers.mjs'
import {Per,openPer} from './prime-cyclic-period-helpers.mjs'
import {sameMod,msym,mtrans,changeM} from '../tools/modular.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
const [mod,coef,m0,old,newQ,newY,cc,tail]=vars('mod coeff m oldPower newPower newValue oldCoeff tailAmount');
const liftProp=(p,n)=>{const [Q,z]=vars('exponent value');return every([Q,z],impl(P(p,n,Q),P(s(p),Q,z),ex(cc,and(eq(z,add(1,mul(mul(p,Q),cc))),neg(dvd(p,cc))))))};
const liftValue=(p,Q,z)=>{const c=v('coefficient');return ex(c,and(eq(z,add(1,mul(mul(p,Q),c))),neg(dvd(p,c))))};
const baseEq=via(s(p),samePower(s(p),1,z,s(p),change(f=>P(s(p),f,z),Q,1,zeroPower(p,Q),'hyp'),onePower(s(p))),add(1,mul(mul(p,1),1)),'ring',rw(Q,1,zeroPower(p,Q)));
const liftBase=gens([Q,z],intros(2,witness(1,both(baseEq,apply('nat_prime_not_dvd_one',[p])))));
const previous=invoke([U,V],[P(p,n,U),P(s(p),U,V)],liftValue(p,U,V),[r,y]);
const A=mul(mul(p,r),cc);
const powerExponent=(a,k,x,r,z)=>{const [j,u]=vars('exp value');return invoke([j,u],[P(x,j,u)],P(a,mul(k,j),u),[r,z],[],apply('power_mul_exponents',[a,k,x]))};
const eNew=eq(Q,mul(r,p));
const xEq=eq(z,w);
const pDivA=witness(mul(r,cc),'ring');
const newCoefficient=mul(cc,add(1,mul(p,tail)));
const noDivTail=intro(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),apply('dvd_remove_left',[p,mul(p,tail),1],[witness(tail,'ring'),change(f=>dvd(p,f),add(1,mul(p,tail)),add(mul(p,tail),1),'ring','hyp')])));
const nextNoDvd=apply('nat_prime_not_dvd_mul',[p,cc,add(1,mul(p,tail))],['hyp','hyp',noDivTail]);
const nextEq=via(w,'hyp',add(add(1,mul(p,A)),mul(mul(mul(p,p),A),tail)),'hyp',add(1,mul(mul(p,mul(r,p)),newCoefficient)),'ring',rw(Q,mul(r,p),'hyp'));
const liftStep=gens([Q,z],intros(2,peelPower(p,n,Q,r,readPower(s(p),r,y,obtain(cc,and(eq(y,add(1,A)),neg(dvd(p,cc))),previous,unpack([eq(y,add(1,A)),neg(dvd(p,cc))],'hyp',readPower(y,p,w,have(xEq,samePower(s(p),Q,z,w,'hyp',change(f=>P(s(p),f,w),mul(r,p),Q,sym(),powerExponent(s(p),r,y,p,w))),obtain(tail,eq(w,add(add(1,mul(p,A)),mul(mul(mul(p,p),A),tail))),apply('scope_one_add_prime_binomial_lift',[p,A,w],['hyp','hyp',pDivA,change(f=>P(f,p,w),y,s(A),via(add(1,A),'hyp','ring'),'hyp')]),witness(newCoefficient,both(nextEq,nextNoDvd)))))))))));
lemma('lift_prime_power_exact_coeff',[p],[Pr(p),le(3,p)],all(n,liftProp(p,n)),induct(n,liftBase,liftStep));
const liftAt=(p,n,Q,z,pr,po)=>{const [i,j,t]=vars('exp power result');return invoke([j,t],[P(p,n,j),P(s(p),j,t)],liftValue(p,j,t),[Q,z],[pr,po],spec(i,liftProp(p,i),n,apply('lift_prime_power_exact_coeff',[p])))};
const pExp=eq(mod,mul(Q,p));
const perQ=readPower(s(p),Q,z,obtain(cc,and(eq(z,add(1,mul(mul(p,Q),cc))),neg(dvd(p,cc))),liftAt(p,n,Q,z,'hyp','hyp'),unpack([eq(z,add(1,mul(mul(p,Q),cc))),neg(dvd(p,cc))],'hyp',witness(z,both('hyp',witnesses([0,cc],via(add(1,mul(mul(p,Q),cc)),via(z,'ring','hyp'),add(1,mul(mul(Q,p),cc)),'ring',rw(mod,mul(Q,p),'hyp'))))))));
lemma('lift_prime_power_period',[p,n,Q,mod],[Pr(p),le(3,p),P(p,n,Q),P(p,s(n),mod)],Per(mod,s(p),Q),have(pExp,samePower(p,s(n),mod,mul(Q,p),'hyp',stepPower(p,n,Q)),perQ));
const nExp=eq(Q,mul(r,p));
const qMod=eq(mod,mul(Q,p));
const coeffEq=eq(z,add(1,mul(mul(p,r),cc)));
const md=apply('mod_eq_zero_dvd',[mod,mul(mul(p,r),cc)],[apply('nat_mod_eq_add_left_cancel_prime',[mod,mul(mul(p,r),cc),0,1],[changeM(mod,add(1,mul(mul(p,r),cc)),add(1,0),z,1,'hyp','hyp','ring')])]);
const nPer=obtain(cc,and(coeffEq,neg(dvd(p,cc))),liftAt(p,n,r,z,'hyp','hyp'),unpack([coeffEq,neg(dvd(p,cc))],'hyp',factor(mod,mul(mul(p,r),cc),tail,
  mp(dvd(p,cc),'hyp',witness(tail,mulCancel(mul(p,tail),cc,mul(p,r),
    via(mul(mul(mul(r,p),p),tail),'ring',mul(mul(Q,p),tail),congr(t,mul(mul(t,p),tail),mul(r,p),Q,sym()),mul(mod,tail),congr(t,mul(t,tail),mul(Q,p),mod,sym()),mul(mul(p,r),cc),'hyp','ring'),nonzero(mul(p,r),posMul(p,r,weaken(1,p,bound(p)),powPos(p,n,r,weaken(1,p,bound(p)),'hyp')))))),md)));
lemma('lift_prime_power_nonperiod',[p,n,r,Q,mod],[Pr(p),le(3,p),P(p,n,r),P(p,s(n),Q),P(p,s(s(n)),mod)],neg(Per(mod,s(p),r)),have(nExp,samePower(p,s(n),Q,mul(r,p),'hyp',stepPower(p,n,r)),have(qMod,samePower(p,s(s(n)),mod,mul(Q,p),'hyp',stepPower(p,s(n),Q)),intro(openPer(mod,s(p),r,z,nPer)))));
const orderGoal=(p,n,Q,mod)=>Ord(mod,s(p),Q);
const ordBase=obtain(d,Ord(mod,s(p),d),apply('primitive_order_from_period',[mod,s(p),Q],[powPos(p,n,Q,weaken(1,p,bound(p)),'hyp'),apply('lift_prime_power_period',[p,n,Q,mod])]),have(dvd(d,Q),ordDvd(mod,s(p),d,Q,'hyp',apply('lift_prime_power_period',[p,n,Q,mod])),have(eq(d,Q),via(1,apply('dvd_one',[d],[change(f=>dvd(d,f),Q,1,zeroPower(p,Q,change(f=>P(p,f,Q),n,0,'hyp','hyp')),'hyp')]),sym(zeroPower(p,Q,change(f=>P(p,f,Q),n,0,'hyp','hyp')))),change(f=>Ord(mod,s(p),f),d,Q,'hyp','hyp'))));
const [i]=vars('previous exponent');
const neqD=readPower(p,i,r,mp(Per(mod,s(p),r),apply('lift_prime_power_nonperiod',[p,i,r,Q,mod],['hyp','hyp','hyp',change(f=>P(p,f,Q),n,s(i),'hyp','hyp'),change(f=>P(p,f,mod),s(n),s(s(i)),congr(t,s(t),n,s(i)),'hyp')]),ordPer(mod,s(p),d,r,'hyp',apply('primitive_prime_power_proper_divisor',[p,i,Q,r,d],['hyp',change(f=>P(p,f,Q),n,s(i),'hyp','hyp'),'hyp','hyp','hyp']))));
const ordHigher=obtain(d,Ord(mod,s(p),d),apply('primitive_order_from_period',[mod,s(p),Q],[powPos(p,n,Q,weaken(1,p,bound(p)),'hyp'),apply('lift_prime_power_period',[p,n,Q,mod])]),have(dvd(d,Q),ordDvd(mod,s(p),d,Q,'hyp',apply('lift_prime_power_period',[p,n,Q,mod])),cases(Ord(mod,s(p),Q),eq(d,Q),change(f=>Ord(mod,s(p),f),d,Q,'hyp','hyp'),absurd(neqD))));
const finalOrder=cases(Ord(mod,s(p),Q),eq(n,0),ordBase,obtain(i,eq(n,s(i)),prev(n),ordHigher));
lemma('scope_odd_prime_power_order',[p,n,Q,mod],[Pr(p),le(3,p),P(p,n,Q),P(p,s(n),mod)],Ord(mod,s(p),Q),finalOrder);
