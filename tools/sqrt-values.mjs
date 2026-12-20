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
import {sq,sqLE,sameRoot,readRoot,lowerRoot,upperRoot,toRoot,fromRoot,asSquare,
  squarePower} from './sqrt.mjs'

const [a,b,x,y,z,u,t,k]=vars('a b root second result temporary placeholder k')
const inc=n=>add(n,1)
const chosen=all(x,imp(S(a,x),eq(b,x)))
const low=le(sq(b),a),high=lt(a,sq(inc(b)))
const inRange=readRoot(a,x,change(t=>S(a,t),x,b,sym(invoke([u],[S(a,u)],eq(b,u),[x])),'hyp'))
const atMost=lowerRoot(a,b,inRange)
const atLeast=change(t=>lt(a,t),sq(s(b)),sq(inc(b)),'ring',upperRoot(a,b,inRange))
const rootBack=(p,q)=>gen(x,intro(sameRoot(a,b,x,
  both(p,change(t=>lt(a,t),sq(inc(b)),sq(s(b)),'ring',q)))))
lemma('nat_eq_sqrt',[a,b],[],iff(chosen,and(low,high)),
  both(intro(both(atMost,atLeast)),intro(rootBack(left(high),right(low)))))

const bottom=all(y,imp(P(b,2,y),le(y,a)))
const top=all(y,imp(P(inc(b),2,y),lt(a,y)))
const byPow=(n,f,d)=>gen(y,intro(change(f,sq(n),y,sym(asSquare(n,y)),d)))
const getPow=(n,f,d='hyp')=>invoke([u],[P(n,2,u)],f(u),[sq(n)],[squarePower(n)],d)
lemma('nat_eq_sqrt_prime',[a,b],[],iff(chosen,and(bottom,top)),
  both(intro(both(byPow(b,t=>le(t,a),atMost),byPow(inc(b),t=>lt(a,t),atLeast))),
    intro(rootBack(getPow(b,t=>le(t,a),left(top)),getPow(inc(b),t=>lt(a,t),right(bottom))))))

const fixRoot=(a,b,x,p)=>change(t=>S(a,t),x,b,p,'hyp')
const requireRoot=(a,b,d)=>readRoot(a,x,have(S(a,b),
  fixRoot(a,b,x,invoke([u],[S(a,u)],eq(u,b),[x])),d))
const states=(a,b)=>all(x,imp(S(a,x),eq(x,b)))
lemma('nat_le_three_of_sqrt_eq_one',[a],[states(a,1)],le(a,3),
  requireRoot(a,1,unsucc(a,3,change(t=>lt(a,t),sq(2),4,'ring',upperRoot(a,1)))))
const grows=convert(s(a),sq(a),s(mul(1,a)),sq(a),
  timesLt(1,a,a,a,'hyp',weaken(1,a),refl(a)))
lemma('self_lt_square',[a],[lt(1,a)],lt(a,sq(a)),grows)
lemma('sqrt_shrinks',[a,x],[lt(1,a),S(a,x)],lt(x,a),
  notLe(a,x,intro(conflict(a,sq(a),apply('self_lt_square',[a]),fromRoot(a,a,x)))))
lemma('nat_sqrt_lt_self',[a],[lt(1,a)],all(x,imp(S(a,x),lt(x,a))),
  gen(x,intro(apply('sqrt_shrinks',[a,x]))))
lemma('nat_sqrt_pos',[a],[],iff(all(x,imp(S(a,x),lt(0,x))),lt(0,a)),
  both(intro(readRoot(a,x,ltLe(0,x,a,invoke([u],[S(a,u)],lt(0,u),[x]),apply('nat_sqrt_le_self',[a,x])))),
    intro(gen(x,intro(toRoot(1,a,x,change(t=>le(t,a),1,sq(1),'ring','hyp')))))))

// All values from b² through b² + 2b have the same integer square root.
const start=sq(b),end=add(start,a)
const topGap=convert(s(end),sq(s(b)),s(end),s(add(start,add(b,b))),
  succLe(end,add(start,add(b,b)),plus(start,start,a,add(b,b),refl(start))))
lemma('sqrt_interval',[a,b],[le(a,add(b,b))],S(end,b),both(witness(a),topGap))
const chosenGap=apply('sqrt_interval',[a,b])
lemma('nat_sqrt_add_eq',[a,b],[le(a,add(b,b))],states(end,b),gen(x,intro(sameRoot(end,x,b,'hyp',chosenGap))))
lemma('nat_sqrt_add_eq_prime',[a,b],[le(a,add(b,b))],
  every([y,x],impl(P(b,2,y),S(add(y,a),x),eq(x,b))),
  gens([y,x],intros(2,sameRoot(end,x,b,change(t=>S(add(t,a),x),y,start,asSquare(b,y),'hyp'),chosenGap))))
lemma('nat_sqrt_eq',[a,x],[S(sq(a),x)],eq(x,a),sameRoot(sq(a),x,a,'hyp',use('sqrt_square',a)))
lemma('nat_sqrt_eq_prime',[a,y,x],[P(a,2,y),S(y,x)],eq(x,a),
  apply('nat_sqrt_eq',[a,x],[change(t=>S(t,x),y,sq(a),asSquare(a,y),'hyp')]))
lemma('nat_sqrt_succ_le_succ_sqrt',[a,y,x],[S(s(a),y),S(a,x)],le(y,s(x)),
  toRoot(y,sq(s(x)),s(x),trans(sq(y),s(a),sq(s(x)),lowerRoot(s(a),y),upperRoot(a,x)),
    use('sqrt_square',s(x))))

const atZero=use('sqrt_at_zero')
const atOne=both(witness(0),witness(2)),atTwo=both(witness(1),witness(1))
lemma('nat_sqrt_zero',[x],[S(0,x)],eq(x,0),sameRoot(0,x,0,'hyp',atZero))
lemma('nat_sqrt_one',[x],[S(1,x)],eq(x,1),sameRoot(1,x,1,'hyp',atOne))
lemma('nat_sqrt_two',[x],[S(2,x)],eq(x,1),sameRoot(2,x,1,'hyp',atTwo))
lemma('nat_sqrt_eq_zero',[a],[],iff(states(a,0),eq(a,0)),
  both(intro(requireRoot(a,0,apply('rp_zero_equal',[a],
    [unsucc(a,0,change(t=>lt(a,t),sq(1),1,'ring',upperRoot(a,0)))]))),
    intro(gen(x,intro(apply('nat_sqrt_zero',[x],[change(t=>S(t,x),a,0,'hyp','hyp')]))))))
lemma('nat_add_one_sqrt_le_of_ne_zero',[a],[neg(eq(a,0))],all(x,imp(S(inc(a),x),le(x,a))),
  gen(x,intro(unsucc(x,a,change(t=>lt(x,t),inc(a),s(a),'ring',
    apply('sqrt_shrinks',[inc(a),x],[convert(2,inc(a),s(1),s(a),succLe(1,a,pos(a)))]))))))
