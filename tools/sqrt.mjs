import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {power as P,sqrt as S,log2 as L} from './graphs.mjs'
import {either} from './sequence.mjs'
import {readPower,samePower} from './recursion.mjs'
import {pos,iff,forward,reverse,contradict} from './divisibility.mjs'
import {onePower,powerValue,zeroPower} from './power.mjs'
import {powPos} from './fact.mjs'

const [a,b,c,x,y,z,w,k,u,t,n,p,q,r]=vars('a b c root second z w k u temporary n p q r')
export const sq=x=>mul(x,x)
export const sqLE=(x,y,h)=>times(x,y,x,y,h,h)
export const lowerRoot=(a,x,d)=>left(lt(a,sq(s(x))),d)
export const upperRoot=(a,x,d)=>right(le(sq(x),a),d)
export const squarePower=x=>use('power_at_two',x)
export const asSquare=(x,y,p)=>samePower(x,2,y,sq(x),p,squarePower(x))
export const readRoot=(a,x,d)=>obtain(x,S(a,x),use('sqrt_total',a),d)

lemma('square_succ_strict',[x],[],lt(sq(x),sq(s(x))),witness(add(x,x)))
lemma('sqrt_square',[x],[],S(sq(x),x),both(refl(sq(x)),use('square_succ_strict',x)))
lemma('sqrt_at_zero',[],[],S(0,0),both(witness(0),witness(0)))
const cap=sq(s(x))
const rise=eqLE(cap,s(a),notLt(s(a),cap),upperRoot(a,x))
const carry=witness(s(x),change(t=>S(t,s(x)),cap,s(a),rise,use('sqrt_square',s(x))))
const stay=witness(x,both(trans(sq(x),a,s(a),lowerRoot(a,x),use('le_succ',a)),'hyp'))
lemma('sqrt_step',[a,x],[S(a,x)],ex(y,S(s(a),y)),
  cases(ex(y,S(s(a),y)),lt(s(a),cap),stay,carry))
lemma('sqrt_total',[],[],all(a,ex(x,S(a,x))),
  induct(a,witness(0,use('sqrt_at_zero')),obtain(x,S(a,x),'hyp',apply('sqrt_step',[a,x]))))

const contradictSquare=(a,x,y,h,p)=>conflict(a,sq(s(y)),upperRoot(a,y,p),
  trans(sq(s(y)),sq(x),a,sqLE(s(y),x),h))
lemma('le_sqrt_of_square_le',[a,x,y],[le(sq(x),a),S(a,y)],le(x,y),
  notLt(y,x,intro(contradictSquare(a,x,y))))
export const toRoot=(x,a,y,h,p)=>apply('le_sqrt_of_square_le',[a,x,y],[h,p])
export const fromRoot=(x,a,y,h,p)=>trans(sq(x),sq(y),a,sqLE(x,y,h),lowerRoot(a,y,p))
lemma('sqrt_unique',[a,x,y],[S(a,x),S(a,y)],eq(x,y),
  eqLE(x,y,toRoot(x,a,y,lowerRoot(a,x)),toRoot(y,a,x,lowerRoot(a,y))))
export const sameRoot=(a,x,y,p,q)=>apply('sqrt_unique',[a,x,y],[p,q])
lemma('sqrt_lower',[a,x],[S(a,x)],le(sq(x),a),lowerRoot(a,x))
lemma('sqrt_upper',[a,x],[S(a,x)],lt(a,sq(s(x))),upperRoot(a,x))
lemma('nat_sqrt_le_prime',[a,x,y],[S(a,x),P(x,2,y)],le(y,a),
  change(t=>le(t,a),sq(x),y,sym(asSquare(x,y)),lowerRoot(a,x)))
lemma('nat_lt_succ_sqrt_prime',[a,x,y],[S(a,x),P(s(x),2,y)],lt(a,y),
  change(t=>lt(a,t),sq(s(x)),y,sym(asSquare(s(x),y)),upperRoot(a,x)))

const sum4=(x,y,z,w)=>add(add(mul(x,y),z),w)
const limit=sum4(x,x,x,x)
const upto=unsucc(a,limit,change(t=>le(s(a),t),cap,s(limit),'ring',upperRoot(a,x)))
const reduce=rw(y,x,sameRoot(a,y,x),rw(z,x,sameRoot(a,z,x),rw(w,x,sameRoot(a,w,x))))
lemma('nat_sqrt_le_add',[a,x,y,z,w],[S(a,x),S(a,y),S(a,z),S(a,w)],le(a,sum4(x,y,z,w)),
  change(t=>le(a,t),limit,sum4(x,y,z,w),sym(reduce),upto))
lemma('nat_sqrt_le_self',[a,x],[S(a,x)],le(x,a),
  trans(x,sq(x),a,use('self_le_square',x),lowerRoot(a,x)))
lemma('nat_sqrt_le_sqrt',[a,b],[le(a,b)],every([x,y],impl(S(a,x),S(b,y),le(x,y))),
  gens([x,y],intros(2,toRoot(x,b,y,trans(sq(x),a,b,lowerRoot(a,x))))))

// The graph binders belong only to the atom containing a square root
// or a power. Every direction below handles the actual binder order.
const rootLe=all(x,imp(S(b,x),le(a,x))),powLe=all(y,imp(P(a,2,y),le(y,b)))
const first=readRoot(b,x,fromRoot(a,b,x,invoke([u],[S(b,u)],le(a,u),[x])))
const last=h=>gen(x,intro(toRoot(a,b,x,h)))
lemma('nat_le_sqrt',[a,b],[],iff(rootLe,le(sq(a),b)),both(intro(first),intro(last())))
lemma('nat_le_sqrt_prime',[a,b],[],iff(rootLe,powLe),
  both(intro(gen(y,intro(change(t=>le(t,b),sq(a),y,sym(asSquare(a,y)),first)))),
    intro(last(invoke([u],[P(a,2,u)],le(u,b),[sq(a)],[squarePower(a)])))))
const rootLt=all(x,imp(S(a,x),lt(x,b))),powLt=all(y,imp(P(b,2,y),lt(a,y)))
const ltFirst=readRoot(a,x,ltLe(a,cap,sq(b),upperRoot(a,x),
  sqLE(s(x),b,invoke([u],[S(a,u)],lt(u,b),[x]))))
const ltLast=h=>gen(x,intro(notLe(b,x,intro(conflict(a,sq(b),h,fromRoot(b,a,x))))))
lemma('nat_sqrt_lt',[a,b],[],iff(rootLt,lt(a,sq(b))),both(intro(ltFirst),intro(ltLast())))
lemma('nat_sqrt_lt_prime',[a,b],[],iff(rootLt,powLt),
  both(intro(gen(y,intro(change(t=>lt(a,t),sq(b),y,sym(asSquare(b,y)),ltFirst)))),
    intro(ltLast(invoke([u],[P(b,2,u)],lt(a,u),[sq(b)],[squarePower(b)])))))
