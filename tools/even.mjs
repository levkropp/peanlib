import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {modEq as M,sub,remainder as R,division as D,quotient as Q,even,odd} from './graphs.mjs'
import {divides as dvd,either} from './sequence.mjs'
import {pos,iff,factor,forward,reverse,contradict,dvdLE} from './divisibility.mjs'
import {subEq,subZero} from './truncated.mjs'
import {mtrans,msym,changeM,sameMod} from './modular.mjs'
import {identity,readQ,readR,sameRemainder,remBound,residuesEqual} from './mod-order.mjs'

const [a,b,x,y,z,p,q,r,k,u,w,t]=vars('a b result y z quotientA quotientB residue half first second temporary')
import {remIs,readRem,toMod,fromMod,oneMod} from './parity.mjs'

const twice=a=>mul(2,a),bit=a=>add(twice(a),1)
const Ev=even,div2=a=>dvd(2,a),half=a=>remIs(a,2,0)
const double=(a,x)=>eq(a,add(x,x))
lemma('even_iff_two_dvd',[a],[],iff(Ev(a),div2(a)),
  both(intro(obtain(k,double(a,k),'hyp',witness(k,via(add(k,k),'ring',sym())))),
    intro(factor(2,a,k,witness(k,via(twice(k),sym(),'ring'))))))
export const evenDvd=(a,d)=>forward(Ev(a),div2(a),use('even_iff_two_dvd',a),d)
export const dvdEven=(a,d)=>reverse(Ev(a),div2(a),use('even_iff_two_dvd',a),d)
export const modEven=(a,d)=>dvdEven(a,apply('mod_eq_zero_dvd',[2,a],[d]))
export const evenMod=(a,d)=>apply('dvd_mod_eq_zero_nat',[2,a],[evenDvd(a,d)])
lemma('nat_even_iff',[a],[],iff(Ev(a),half(a)),
  both(intro(fromMod(a,2,0,evenMod(a))),intro(modEven(a,toMod(a,2,0)))))
lemma('remainder_two_cases',[a,x],[R(a,2,x)],either(eq(x,0),eq(x,1)),
  intro(eqLE(x,1,unsucc(x,1,remBound(a,2,x,posSucc(1))),pos(x))))
const nonzero=intro(mp(Ev(a),'hyp',dvdEven(a,
  forward(eq(x,0),div2(a),apply('remainder_eq_zero_iff_dvd',[a,2,x])))))
const oddR=readR(a,2,x,mp(eq(0,1),ne(0,1,posSucc(0)),via(x,sym(
  readRem(a,2,0,x,forward(Ev(a),half(a),use('nat_even_iff',a)))),readRem(a,2,1,x))))
lemma('nat_not_even_iff',[a],[],iff(neg(Ev(a)),oneMod(a)),
  both(intro(gen(x,intro(mp(neg(eq(x,0)),apply('remainder_two_cases',[a,x]),nonzero)))),
    intro(intro(oddR))))
export const isOdd=(a,d)=>forward(neg(Ev(a)),oneMod(a),use('nat_not_even_iff',a),d)
export const oddNotEven=(a,d)=>reverse(neg(Ev(a)),oneMod(a),use('nat_not_even_iff',a),d)
lemma('nat_not_even_one',[],[],neg(Ev(1)),oddNotEven(1,fromMod(1,2,1,use('nat_mod_eq_refl',2,1))))
lemma('nat_two_not_dvd_two_mul_add_one',[a],[],neg(div2(bit(a))),use('nat_not_two_dvd_bit1',a))

// Congruence modulo two is equality of the two parity tests.
export const sameParity=(a,b)=>iff(Ev(a),Ev(b))
const moveEven=(a,b,p,d)=>modEven(b,mtrans(2,b,a,0,msym(2,a,b,p),evenMod(a,d)))
const ifEven=mtrans(2,a,0,b,evenMod(a),
  msym(2,b,0,evenMod(b,forward(Ev(a),Ev(b)))))
const ifOdd=mtrans(2,a,1,b,toMod(a,2,1,isOdd(a)),
  msym(2,b,1,toMod(b,2,1,isOdd(b,intro(mp(Ev(a),'hyp',reverse(Ev(a),Ev(b))))))))
lemma('congruent_two_iff_even',[a,b],[],iff(M(2,a,b),sameParity(a,b)),
  both(intro(both(intro(moveEven(a,b)),intro(moveEven(b,a,msym(2,a,b))))),
    intro(cases(M(2,a,b),Ev(a),ifEven,ifOdd))))
export const toParity=(a,b,h)=>forward(M(2,a,b),sameParity(a,b),use('congruent_two_iff_even',a,b),h)
export const fromParity=(a,b,h)=>reverse(M(2,a,b),sameParity(a,b),use('congruent_two_iff_even',a,b),h)
const twiceEven=evenMod(add(b,b),witness(b,'rfl'))
const sum=add(a,b),bothB=add(b,b)
const ifSum=apply('nat_mod_eq_add_right_cancel_prime',[2,a,b,b],[
  mtrans(2,sum,0,bothB,evenMod(sum),msym(2,bothB,0,twiceEven))])
const ifTests=mtrans(2,sum,bothB,0,
  apply('nat_mod_eq_add_right',[2,a,b,b],[fromParity(a,b)]),twiceEven)
lemma('nat_even_add',[a,b],[],iff(Ev(sum),sameParity(a,b)),
  both(intro(toParity(a,b,ifSum)),intro(modEven(sum,ifTests))))
const inc=a=>add(a,1)
export const sumEven=(a,b,h)=>reverse(Ev(add(a,b)),sameParity(a,b),use('nat_even_add',a,b),h)
export const evenSum=(a,b,h)=>forward(Ev(add(a,b)),sameParity(a,b),use('nat_even_add',a,b),h)
lemma('nat_even_add_one',[a],[],iff(Ev(inc(a)),neg(Ev(a))),
  both(intro(intro(mp(Ev(1),use('nat_not_even_one'),forward(Ev(a),Ev(1),evenSum(a,1))))),
    intro(sumEven(a,1,both(intro(contradict(Ev(a))),intro(contradict(Ev(1),use('nat_not_even_one'))))))))

// For ordered arguments, the exact gap is divisible by two iff their
// residues agree. The graph remains total outside this implication.
const subEven=all(x,imp(sub(a,b,x),Ev(x)))
const splitGap=apply('mod_eq_gap',[2,b,a,x],[subEq(a,b,x)])
const takeGap=invoke([u],[sub(a,b,u)],Ev(u),[x])
const evenGap=msym(2,b,a,reverse(M(2,b,a),div2(x),splitGap,evenDvd(x,takeGap)))
const wantGap=forward(M(2,b,a),div2(x),splitGap,msym(2,a,b,fromParity(a,b)))
lemma('nat_even_sub',[a,b],[le(b,a)],iff(subEven,sameParity(a,b)),
  both(intro(obtain(x,sub(a,b,x),use('sub_total',a,b),toParity(a,b,evenGap))),
    intro(gen(x,intro(dvdEven(x,wantGap))))))

const product=mul(a,b),someEven=either(Ev(a),Ev(b))
const leftMul=factor(2,a,k,dvdEven(product,witness(mul(k,b),via(mul(twice(k),b),'ring',
  congr(t,mul(t,b),twice(k),a)))),evenDvd(a))
const rightMul=factor(2,b,k,dvdEven(product,witness(mul(k,a),via(mul(a,twice(k)),'ring',
  congr(t,mul(a,t),twice(k),b)))),evenDvd(b))
const noFactor=mp(Ev(product),oddNotEven(product,apply('nat_odd_mul_odd',[a,b],[isOdd(a),isOdd(b)])))
lemma('nat_even_mul',[a,b],[],iff(Ev(product),someEven),
  both(intro(intro(['dne',intro(noFactor)])),
    intro(cases(Ev(product),Ev(a),leftMul,have(Ev(b),mp(neg(Ev(a)),'hyp'),rightMul)))))
const evenFactor=(a,b,d)=>reverse(Ev(mul(a,b)),either(Ev(a),Ev(b)),use('nat_even_mul',a,b),d)
lemma('nat_even_mul_succ_self',[a],[],Ev(mul(a,inc(a))),
  evenFactor(a,inc(a),intro(reverse(Ev(inc(a)),neg(Ev(a)),use('nat_even_add_one',a)))))
const zeroProduct=change(t=>Ev(t),0,mul(a,x),via(mul(a,0),'ring',
  congr(t,mul(a,t),0,x,sym(subZero(a,1,x,opposite(1,a))))),witness(0))
const predProduct=change(t=>Ev(t),mul(x,inc(x)),mul(a,x),
  via(mul(add(1,x),x),'ring',congr(t,mul(t,x),add(1,x),a,subEq(a,1,x))),
  use('nat_even_mul_succ_self',x))
lemma('nat_even_mul_pred_self',[a,x],[sub(a,1,x)],Ev(mul(a,x)),
  cases(Ev(mul(a,x)),le(1,a),predProduct,zeroProduct))
const byTwo=apply('mul_quotient_of_dvd',[2,a,x],[evenDvd(a)])
lemma('nat_two_mul_div_two_of_even',[a],[Ev(a)],all(x,imp(Q(a,2,x),eq(twice(x),a))),
  gen(x,intro(byTwo)))
lemma('nat_div_two_mul_two_of_even',[a],[Ev(a)],all(x,imp(Q(a,2,x),eq(mul(x,2),a))),
  gen(x,intro(via(twice(x),'ring',byTwo))))
lemma('nat_one_lt_of_ne_zero_of_even',[a],[neg(eq(a,0)),Ev(a)],lt(1,a),dvdLE(2,a,evenDvd(a)))
const equalParity=both(intro('hyp'),intro('hyp'))
lemma('nat_add_one_lt_of_even',[a,b],[Ev(b),Ev(a),lt(b,a)],lt(inc(b),a),
  change(t=>le(t,a),add(b,2),s(inc(b)),'ring',
    apply('nat_mod_eq_add_le_of_lt',[2,b,a],[fromParity(b,a,equalParity)])))
