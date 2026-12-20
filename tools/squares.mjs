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

const [a,b,c,x,y,z,u,w,t]=vars('a b c first second value index value2 temporary')
const inc=n=>add(n,1)
const isSquare=(a,b)=>eq(sq(b),a)
const perfect=a=>ex(z,isSquare(a,z))
const squareAt=(b,f)=>all(y,imp(P(b,2,y),f(y)))
const fromPower=(b,f,d='hyp')=>invoke([u],[P(b,2,u)],f(u),[sq(b)],[squarePower(b)],d)
const toPower=(b,f,d)=>gen(y,intro(change(f,sq(b),y,sym(asSquare(b,y)),d)))
const perfectPow=a=>ex(z,squareAt(z,t=>eq(t,a)))
const squareWitness=(a,b)=>fromPower(b,t=>eq(t,a))
const squareGraph=(a,b,x,p)=>change(t=>S(t,x),a,sq(b),sym(p),'hyp')
lemma('sqrt_of_square_witness',[a,b,x],[isSquare(a,b),S(a,x)],eq(x,b),
  apply('nat_sqrt_eq',[b,x],[squareGraph(a,b,x)]))
const isRoot=(a,b,x,d)=>apply('sqrt_of_square_witness',[a,b,x],[d])
const repeated=every([x,y],impl(S(a,x),S(a,y),eq(mul(x,y),a)))
const readRepeated=invoke([u,w],[S(a,u),S(a,w)],eq(mul(u,w),a),[x,x])
const fromRepeated=readRoot(a,x,witness(x,readRepeated))
const factor=via(sq(b),rw(x,b,isRoot(a,b,x),rw(y,b,isRoot(a,b,y))),'hyp')
lemma('nat_exists_mul_self',[a],[],iff(perfect(a),repeated),
  both(intro(obtain(b,isSquare(a,b),'hyp',gens([x,y],intros(2,factor)))),intro(fromRepeated)))
const repeatedPow=every([x,y],impl(S(a,x),P(x,2,y),eq(y,a)))
const withPowers=invoke([u,w],[S(a,u),P(u,2,w)],eq(w,a),[x,sq(x)],['hyp',squarePower(x)])
const pullPow=readRoot(a,x,witness(x,toPower(x,t=>eq(t,a),withPowers)))
const pushPow=obtain(b,squareAt(b,t=>eq(t,a)),'hyp',
  have(isSquare(a,b),squareWitness(a,b),gens([x,y],intros(2,via(sq(x),asSquare(x,y),
    sq(b),congr(t,sq(t),x,b,isRoot(a,b,x)),'hyp')))))
lemma('nat_exists_mul_self_prime',[a],[],iff(perfectPow(a),repeatedPow),
  both(intro(pushPow),intro(pullPow)))

const small=convert(s(sq(x)),inc(a),s(sq(x)),s(a),succLe(sq(x),a,lowerRoot(a,x)))
const big=convert(inc(a),sq(inc(x)),s(a),sq(s(x)),upperRoot(a,x))
lemma('nat_sqrt_mul_sqrt_lt_succ',[a,x,y],[S(a,x),S(a,y)],lt(mul(x,y),inc(a)),
  change(t=>lt(mul(x,t),inc(a)),x,y,sameRoot(a,x,y),small))
lemma('nat_sqrt_mul_sqrt_lt_succ_prime',[a,x,y],[S(a,x),P(x,2,y)],lt(y,inc(a)),
  change(t=>lt(t,inc(a)),sq(x),y,sym(asSquare(x,y)),small))
lemma('nat_succ_le_succ_sqrt',[a,x,y],[S(a,x),S(a,y)],le(inc(a),mul(inc(x),inc(y))),
  change(t=>le(inc(a),mul(inc(x),inc(t))),x,y,sameRoot(a,x,y),big))
lemma('nat_succ_le_succ_sqrt_prime',[a,x,y],[S(a,x),P(inc(x),2,y)],le(inc(a),y),
  change(t=>le(inc(a),t),sq(inc(x)),y,sym(asSquare(inc(x),y)),big))

// A strict gap between consecutive squares has no square witness.
const below=lt(sq(a),b),above=lt(b,sq(inc(a)))
const inside=both(weaken(sq(a),b),change(t=>lt(b,t),sq(inc(a)),sq(s(a)),'ring','hyp'))
const impossible=have(S(b,a),inside,conflict(sq(a),b,'hyp',fromEq(b,sq(a),
  via(sq(c),sym(),congr(t,sq(t),c,a,sym(isRoot(b,c,a)))))))
lemma('nat_not_exists_sq',[a,b],[below,above],neg(perfect(b)),
  intro(obtain(c,isSquare(b,c),'hyp',impossible)))
const gapBelow=fromPower(a,t=>lt(t,b)),gapAbove=fromPower(inc(a),t=>lt(b,t))
lemma('nat_not_exists_sq_prime',[a,b],[squareAt(a,t=>lt(t,b)),squareAt(inc(a),t=>lt(b,t))],
  neg(perfectPow(b)),intro(mp(perfect(b),apply('nat_not_exists_sq',[a,b],[gapBelow,gapAbove]),
    obtain(c,squareAt(c,t=>eq(t,b)),'hyp',witness(c,squareWitness(b,c))))))

const less=n=>all(u,imp(S(a,u),le(n,u)))
const bBelow=trans(sq(b),mul(b,c),a,times(b,b,b,c,refl(b)),fromEq(mul(b,c),a,sym()))
const bWins=gen(z,intro(toRoot(b,a,z,bBelow)))
const forced=opposite(b,c,intro(mp(less(b),'hyp',bWins)))
const cBelow=trans(sq(c),mul(b,c),a,times(c,b,c,c,forced,refl(c)),fromEq(mul(b,c),a,sym()))
lemma('nat_le_sqrt_of_eq_mul',[a,b,c],[eq(a,mul(b,c))],either(less(b),less(c)),
  intro(gen(x,intro(toRoot(c,a,x,cBelow)))))
