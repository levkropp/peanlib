import '../tools/proofs.mjs'
import './cyclic-involution-helpers.mjs'
import './prime-power-euler-helpers.mjs'
import {Ord} from './prime-cyclic-orders-helpers.mjs'
import {Per} from './prime-cyclic-period-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,cancelMulLt,times,trans,notLt,opposite,prev,posPred} from '../tools/order.mjs'
import {power as P,modEq as M,quotient as Q,remainder as R,coprime as C,totient as Tot} from '../tools/graphs.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {iff,forward,reverse,pos,factor,dvdLE} from '../tools/divisibility.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {sumPower,zeroPower} from '../tools/power.mjs'
import {msym,mtrans,changeM,sameMod} from '../tools/modular.mjs'
import {readR,readQ,identity,remBound,sameRemainder} from '../tools/mod-order.mjs'
import {selfDvd} from '../tools/euclid.mjs'
import {cancelCoprime,gcdOne,factorLeft,factorRight} from '../tools/scaling.mjs'
import {tPos} from '../tools/totient.mjs'
const [m,n,a,b,u,w,x,k,z,r,aa,bb,c,d,g,h,t,e,y,j,A,B,D]=vars('m n a b u w x k z r alpha beta c d g h t e y j A B D')
const mod=mul(m,n),sq=x=>mul(x,x)
lemma('cyclic_crt_product_div',[m,n,x],[C(m,n),dvd(m,x),dvd(n,x)],dvd(mod,x),
 factor(m,x,k,have(dvd(n,mul(k,m)),change(z=>dvd(n,z),x,mul(k,m),via(mul(m,k),sym(),'ring'),'hyp'),have(C(n,m),apply('coprime_symm',[m,n]),have(dvd(n,k),cancelCoprime(n,k,m,'hyp','hyp'),factor(n,k,w,witness(w,via(mul(m,mul(n,w)),'ring',mul(m,k),congr(t,mul(m,t),mul(n,w),k,'hyp'),'hyp'))))))))
const build=(a,b)=>gap(k,a,b,reverse(M(mod,a,b),dvd(mod,k),apply('mod_eq_gap',[mod,a,b,k]),apply('cyclic_crt_product_div',[m,n,k],['hyp',forward(M(m,a,b),dvd(m,k),apply('mod_eq_gap',[m,a,b,k])),forward(M(n,a,b),dvd(n,k),apply('mod_eq_gap',[n,a,b,k]))])))
const back=have(le(b,a),opposite(a,b),have(M(m,b,a),msym(m,a,b,'hyp'),have(M(n,b,a),msym(n,a,b,'hyp'),msym(mod,b,a,build(b,a)))))
lemma('cyclic_crt_combine',[m,n,a,b],[C(m,n),M(m,a,b),M(n,a,b)],M(mod,a,b),cases(M(mod,a,b),le(a,b),build(a,b),back))
const inv1=M(m,mul(n,u),1),inv2=M(n,mul(m,w),1),raw=add(mul(a,mul(n,u)),mul(b,mul(m,w)));
const solve=(b,a)=>apply('solve_linear_congruence',[b,a,1,1],[apply('gcd_one_of_coprime',[b,a]),use('one_divides',1),'hyp']);
const mulCong=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_mul',[m,a,b,c,d],[p,q]);const addCong=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_add',[m,a,b,c,d],[p,q])
const congrX=(m,n,a,b,u,w,inv)=>{const A=mul(a,mul(n,u)),B=mul(b,mul(m,w));const first=changeM(m,A,a,A,mul(a,1),apply('nat_mod_eq_mul_left',[m,mul(n,u),1,a],[inv]));const second=apply('dvd_mod_eq_zero_nat',[m,B],[witness(mul(b,w),'ring')]);return changeM(m,add(A,B),a,add(A,B),add(a,0),addCong(m,A,a,B,0,first,second))}
const mraw=congrX(m,n,a,b,u,w,'hyp'),nraw=changeM(n,raw,b,add(mul(b,mul(m,w)),mul(a,mul(n,u))),b,congrX(n,m,b,a,w,u,'hyp'));
const reduced=readR(raw,mod,r,witness(r,pack(remBound(raw,mod,r,posMul(m,n),'hyp'),mtrans(m,r,raw,a,apply('nat_mod_eq_of_dvd',[m,mod,r,raw],[factorLeft(m,n),sameRemainder(raw,mod,r)]),mraw),mtrans(n,r,raw,b,apply('nat_mod_eq_of_dvd',[n,mod,r,raw],[factorRight(m,n),sameRemainder(raw,mod,r)]),nraw))));
lemma('cyclic_crt_residue',[m,n,a,b],[lt(0,m),lt(0,n),C(m,n)],ex(r,conj(lt(r,mod),M(m,r,a),M(n,r,b))),have(C(n,m),apply('coprime_symm',[m,n]),obtain(u,and(lt(u,m),inv1),solve(n,m),unpack([lt(u,m),inv1],'hyp',obtain(w,and(lt(w,n),inv2),solve(m,n),unpack([lt(w,n),inv2],'hyp',reduced))))))
const U=(m,x,y)=>conj(lt(x,m),lt(y,m),M(m,mul(x,y),1));
const sqm=x=>M(mod,sq(x),1);const I=(x)=>and(U(mod,x,x),neg(M(mod,x,1)));
const reflM=(m,x)=>use('nat_mod_eq_refl',m,x)
const prevSquare=obtain(k,eq(a,s(k)),posPred(a,'hyp'),witnesses([0,k],via(sq(a),'ring',sq(s(k)),congr(y,sq(y),a,s(k)),add(1,mul(s(s(k)),k)),'ring',congr(y,add(1,mul(s(y),k)),s(k),a,sym()))));
lemma('cyclic_neg_one_square',[a],[lt(0,a)],M(s(a),sq(a),1),prevSquare)
const mx=(m,a,A)=>mtrans(m,sq(A),sq(a),1,mulCong(m,A,a,A,a,'hyp','hyp'),apply('cyclic_neg_one_square',[a]))
const init=(m,n,A,a,b)=>apply('cyclic_crt_combine',[m,n,sq(A),1],['hyp',mtrans(m,sq(A),sq(a),1,mulCong(m,A,a,A,a,'hyp','hyp'),'hyp'),mtrans(n,sq(A),sq(b),1,mulCong(n,A,b,A,b,'hyp','hyp'),'hyp')])
const distinctAt=(modulus,a,b,A,B,dvdMod,ha,hb,haBound,hbBound)=>intro(mp(eq(a,b),ne(1,a),apply('nat_mod_eq_eq_of_lt_of_lt',[modulus,a,b],[mtrans(modulus,a,A,b,msym(modulus,A,a,ha),mtrans(modulus,A,B,b,apply('nat_mod_eq_of_dvd',[modulus,mod,A,B],[dvdMod,'hyp']),hb)),haBound,hbBound])))
// Generic pairwise separation by differing reduced components, independent of raw CRT construction.
const diff=(N,a,b,A,B,dv)=>intro(mp(M(N,a,b),'hyp',mtrans(N,a,A,b,msym(N,A,a,'hyp'),mtrans(N,A,B,b,apply('nat_mod_eq_of_dvd',[N,mod,A,B],[dv,'hyp']),'hyp'))))
lemma('cyclic_crt_distinct_left',[m,n,a,b,A,B],[M(m,A,a),M(m,B,b),neg(M(m,a,b))],neg(M(mod,A,B)),diff(m,a,b,A,B,factorLeft(m,n)))
lemma('cyclic_crt_distinct_right',[m,n,a,b,A,B],[M(n,A,a),M(n,B,b),neg(M(n,a,b))],neg(M(mod,A,B)),diff(n,a,b,A,B,factorRight(m,n)))
const allI=(A,B,D)=>conj(I(A),I(B),I(D),neg(M(mod,A,B)),neg(M(mod,A,D)),neg(M(mod,B,D)));
const tri=exists([A,B,D],allI(A,B,D));
const prevLt=(a,m)=>unsucc(2,a,change(j=>le(s(2),j),m,s(a),'hyp','hyp'));
const prevBound=(a,m)=>change(j=>lt(a,j),s(a),m,sym(),refl(s(a)));
const oneLT=m=>ltLe(1,2,m,refl(2),weaken(2,m,'hyp'));
const negResid=(m,a)=>intro(mp(eq(1,a),ne(1,a,'hyp'),sym(apply('nat_mod_eq_eq_of_lt_of_lt',[m,a,1],['hyp',prevBound(a,m),oneLT(m)]))));
const negRev=(m,a)=>intro(mp(M(m,a,1),'hyp',msym(m,1,a,'hyp')));
const negSq=(m,a)=>change(j=>M(j,sq(a),1),s(a),m,sym(),apply('cyclic_neg_one_square',[a],[ltLe(0,1,a,posSucc(0),weaken(1,a,'hyp'))]));
const oneSq=m=>changeM(m,sq(1),1,1,1,reflM(m,1));
const crt=(a,b,A,body)=>obtain(A,conj(lt(A,mod),M(m,A,a),M(n,A,b)),apply('cyclic_crt_residue',[m,n,a,b],[ltLe(0,2,m,ne2(),weaken(2,m,'hyp')),ltLe(0,2,n,ne2(),weaken(2,n,'hyp')),'hyp']),unpack([lt(A,mod),M(m,A,a),M(n,A,b)],'hyp',body))
const ne2=()=>witness(1,'ring')
const sqA=init(m,n,A,aa,1) // explicit arguments below avoid absent congruence in context
const squareCRT=(A,a,b,hma,hnb)=>apply('cyclic_crt_combine',[m,n,sq(A),1],['hyp',mtrans(m,sq(A),sq(a),1,mulCong(m,A,a,A,a,'hyp','hyp'),hma),mtrans(n,sq(A),sq(b),1,mulCong(n,A,b,A,b,'hyp','hyp'),hnb)])
const negA=apply('cyclic_crt_distinct_left',[m,n,aa,1,A,1],['hyp',reflM(m,1),'hyp'])
const negB=apply('cyclic_crt_distinct_right',[m,n,bb,1,B,1],['hyp',reflM(n,1),'hyp'])
const negD=apply('cyclic_crt_distinct_left',[m,n,aa,1,D,1],['hyp',reflM(m,1),'hyp'])
const proof3=witnesses([A,B,D],pack(
 both(pack('hyp','hyp',squareCRT(A,aa,1,negSq(m,aa),oneSq(n))),negA),
 both(pack('hyp','hyp',squareCRT(B,1,bb,oneSq(m),negSq(n,bb))),negB),
 both(pack('hyp','hyp',squareCRT(D,aa,bb,negSq(m,aa),negSq(n,bb))),negD),
 apply('cyclic_crt_distinct_left',[m,n,aa,1,A,B]),
 apply('cyclic_crt_distinct_right',[m,n,1,bb,A,D]),
 apply('cyclic_crt_distinct_left',[m,n,1,aa,B,D])))
const candidates=have(lt(1,aa),prevLt(aa,m),have(lt(1,bb),prevLt(bb,n),have(neg(M(m,aa,1)),negResid(m,aa),have(neg(M(m,1,aa)),negRev(m,aa),have(neg(M(n,bb,1)),negResid(n,bb),have(neg(M(n,1,bb)),negRev(n,bb),crt(aa,1,A,crt(1,bb,B,crt(aa,bb,D,proof3)))))))))
lemma('cyclic_crt_three_involutions',[m,n],[lt(2,m),lt(2,n),C(m,n)],tri,obtain(aa,eq(m,s(aa)),posPred(m,ltLe(0,2,m,ne2(),weaken(2,m,'hyp'))),obtain(bb,eq(n,s(bb)),posPred(n,ltLe(0,2,n,ne2(),weaken(2,n,'hyp'))),candidates)))
const unitM=(m,g,h)=>right(lt(h,m),right(lt(g,m),'hyp'))
const unitC=(m,g,h)=>apply('coprime_symm',[g,m],[apply('nat_coprime_of_mul_mod_eq_one',[h,g,m],[unitM(m,g,h)])])
const ordGoal=(m,g)=>ex(d,Ord(m,g,d))
const unitOrder=obtain(t,Tot(m,t),use('totient_total',m),readPower(g,t,z,apply('primitive_order_from_period',[m,g,t],[tPos(m,t,'hyp','hyp'),witness(z,both('hyp',apply('euler_totient_all',[m,g,t,z],[unitC(m,g,h),'hyp','hyp'])))])))
lemma('cyclic_unit_has_order',[m,g,h],[lt(0,m),U(m,g,h)],ordGoal(m,g),unitOrder)
const iSquare=(x)=>right(lt(x,mod),right(lt(x,mod),left(neg(M(mod,x,1)),'hyp')))
const iNonTriv=x=>right(U(mod,x,x),'hyp')
const Reach=(g,x)=>{const [k,z]=vars('exponent value');return exists([k,z],and(P(g,k,z),M(mod,z,x)))}
const reachOpen=(g,x,k,z,body,pr='hyp')=>obtainAll([k,z],and(P(g,k,z),M(mod,z,x)),pr,unpack([P(g,k,z),M(mod,z,x)],'hyp',body))
const reachEq=(g,d,x,y)=>reachOpen(g,x,k,z,reachOpen(g,y,j,w,apply('cyclic_order_involution_unique',[mod,g,d,k,j,z,w,x,y],['hyp','hyp','hyp','hyp','hyp',iSquare(x),iSquare(y),iNonTriv(x),iNonTriv(y)])))
lemma('cyclic_reached_involutions_equal',[m,n,g,d,x,y],[Ord(mod,g,d),I(x),I(y),Reach(g,x),Reach(g,y)],M(mod,x,y),reachEq(g,d,x,y))
const unreachable=(g,d,x,y)=>intro(mp(M(mod,x,y),'hyp',apply('cyclic_reached_involutions_equal',[m,n,g,d,x,y])))
const NCGoal=(g,h)=>ex(x,and(U(mod,x,x),every([e,z],and(impl(P(g,e,z),M(mod,z,x),'bot'),impl(P(h,e,z),M(mod,z,x),'bot')))))
const pick=(x)=>witness(x,both(left(neg(M(mod,x,1)),'hyp'),gens([e,z],both(intros(2,mp(Reach(g,x),'hyp',witnesses([e,z],both('hyp','hyp')))),intros(2,mp(Reach(h,x),'hyp',witnesses([e,z],both('hyp','hyp'))))))))
const d1=v('generatorOrder'),d2=v('inverseOrder')
const goal=NCGoal(g,h)
const noReach=(base,ord,x,y,body)=>have(neg(Reach(base,y)),unreachable(base,ord,x,y),body)
const chooseUnit=cases(goal,Reach(g,A),
 noReach(g,d1,A,B,noReach(g,d1,A,D,cases(goal,Reach(h,B),noReach(h,d2,B,D,pick(D)),pick(B)))),
 cases(goal,Reach(h,A),noReach(h,d2,A,B,noReach(h,d2,A,D,cases(goal,Reach(g,B),noReach(g,d1,B,D,pick(D)),pick(B)))),pick(A)))
const swapU=pack(left(M(mod,mul(g,h),1),right(lt(g,mod),'hyp')),left(and(lt(h,mod),M(mod,mul(g,h),1)),'hyp'),change(t=>M(mod,t,1),mul(g,h),mul(h,g),'ring',unitM(mod,g,h)))
const proveNC=obtain(d1,Ord(mod,g,d1),apply('cyclic_unit_has_order',[mod,g,h],[posMul(m,n,ltLe(0,2,m,ne2(),weaken(2,m,'hyp')),ltLe(0,2,n,ne2(),weaken(2,n,'hyp'))),'hyp']),obtain(d2,Ord(mod,h,d2),apply('cyclic_unit_has_order',[mod,h,g],[posMul(m,n,ltLe(0,2,m,ne2(),weaken(2,m,'hyp')),ltLe(0,2,n,ne2(),weaken(2,n,'hyp'))),swapU]),obtainAll([A,B,D],allI(A,B,D),apply('cyclic_crt_three_involutions',[m,n]),unpack([I(A),I(B),I(D),neg(M(mod,A,B)),neg(M(mod,A,D)),neg(M(mod,B,D))],'hyp',chooseUnit))))
lemma('cyclic_coprime_product_obstruction',[m,n,g,h],[lt(2,m),lt(2,n),C(m,n),U(mod,g,h)],goal,proveNC)
import {odd as O} from '../tools/graphs.mjs'
const oddGT=obtain(k,eq(m,add(mul(2,k),1)),'hyp',have(neg(eq(k,0)),intro(mp(eq(m,1),'hyp',via(add(mul(2,k),1),'hyp',add(mul(2,0),1),congr(t,add(mul(2,t),1),k,0),'ring'))),change(t=>lt(2,t),s(mul(2,k)),m,via(add(mul(2,k),1),'ring',sym()),succLe(2,mul(2,k),change(t=>le(t,mul(2,k)),mul(2,1),2,'ring',times(2,2,1,k,refl(2),pos(k)))))))
lemma('cyclic_odd_gt_two',[m],[O(m),neg(eq(m,1))],lt(2,m),oddGT)
const allObstruction=(g,h)=>every([g,h],imp(U(mod,g,h),NCGoal(g,h)))
const fullOdd=gens([g,h],intro(apply('cyclic_coprime_product_obstruction',[m,n,g,h],[apply('cyclic_odd_gt_two',[m]),apply('cyclic_odd_gt_two',[n]),'hyp','hyp'])))
lemma('scope_cyclic_odd_product_obstruction',[m,n],[O(m),neg(eq(m,1)),O(n),neg(eq(n,1)),C(m,n)],allObstruction(g,h),fullOdd)
const fullStrong=gens([g,h],intro(apply('cyclic_coprime_product_obstruction',[m,n,g,h])))
lemma('scope_cyclic_product_obstruction',[m,n],[lt(2,m),lt(2,n),C(m,n)],allObstruction(g,h),fullStrong)
lemma('scope_cyclic_odd_product_exact',[m,n],[O(m),neg(eq(m,1)),O(n),neg(eq(n,1)),C(m,n)],allObstruction(g,h),apply('scope_cyclic_product_obstruction',[m,n],[apply('cyclic_odd_gt_two',[m]),apply('cyclic_odd_gt_two',[n]),'hyp']))
const fromThree=obtain(d1,Ord(mod,g,d1),apply('cyclic_unit_has_order',[mod,g,h],['hyp','hyp']),obtain(d2,Ord(mod,h,d2),apply('cyclic_unit_has_order',[mod,h,g],['hyp',swapU]),obtainAll([A,B,D],allI(A,B,D),'hyp',unpack([I(A),I(B),I(D),neg(M(mod,A,B)),neg(M(mod,A,D)),neg(M(mod,B,D))],'hyp',chooseUnit))))
lemma('cyclic_three_involution_obstruction',[m,n,g,h],[lt(0,mod),tri,U(mod,g,h)],goal,fromThree)
