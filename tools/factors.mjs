import {vars,s,add,mul,eq,lt,le,neg,imp,and,all,gen,intro,intros,mp,both,witness,via,sym,rw,
  lemma,apply,use,have,invoke,cases} from './calculus.mjs'
import {opposite,change,notLe} from './order.mjs'
import {power as P,coprime as C,sub} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {iff} from './divisibility.mjs'
import {readPower} from './recursion.mjs'
import {subEq,subZero} from './truncated.mjs'
import {readSub,inc} from './log-division.mjs'
import {commonOne,dividesThrough,selfDvd} from './euclid.mjs'
import {dividesMul,cancelCoprime,unscaleDvd} from './scaling.mjs'
import {stepPower} from './power.mjs'
const [a,b,c,d,e,k,t,x,y,z]=vars('a b c d e divisor difference lower upper common')
const ac=mul(a,c),l=inc(ac),h=inc(mul(b,c))
lemma('coprime_one_add_multiple',[a,c],[],C(l,c),gen(z,intros(2,
  apply('dvd_one',[z],[apply('dvd_remove_left',[z,ac,1],[dividesMul(z,a,c)])]))))

const p=mul(t,c),tail=dvd(k,p)
const inOrder=apply('dvd_remove_left',[k,l,p],['hyp',
  change(u=>dvd(k,u),h,add(l,p),via(inc(mul(add(a,t),c)),rw(b,add(a,t),sym(subEq(b,a,t))),'ring'),'hyp')])
const reversed=change(u=>dvd(k,u),0,p,sym(rw(t,0,subZero(b,a,t,opposite(a,b)))),use('divides_zero',k))
const ht=all(t,imp(sub(b,a,t),dvd(t,c)))
const cp=apply('nat_coprime_of_dvd_left',[k,l,c],['hyp',use('coprime_one_add_multiple',a,c)])
const inDifference=cancelCoprime(k,t,c,cases(tail,le(a,b),inOrder,reversed))
lemma('nat_coprime_mul_succ',[a,b,c],[ht],C(l,h),
  gen(k,intros(2,have(C(k,c),cp,readSub(b,a,t,
    commonOne(k,c,k,selfDvd(k),dividesThrough(k,t,c,inDifference,
      invoke([z],[sub(b,a,z)],dvd(z,c),[t]))))))))

// If c = a^d * e and a does not divide e, no higher exponent can divide c.
const specified=all(x,imp(P(a,d,x),eq(mul(x,e),c)))
const divides=all(y,imp(P(a,b,y),dvd(y,c)))
const specX=invoke([z],[P(a,d,z)],eq(mul(z,e),c),[x])
const xb=mul(x,a),xe=mul(x,e)
const xne=intro(mp(eq(c,0),'hyp',via(xe,sym(),rw(x,0,'hyp'))))
const byContradiction=dividesThrough(xb,y,c,
  apply('power_dvd_of_le',[a,s(d),b,xb,y],[notLe(b,d),stepPower(a,d,x)]),
  invoke([z],[P(a,b,z)],dvd(z,c),[y]))
const forbidden=unscaleDvd(x,a,e,change(t=>dvd(xb,t),c,xe,sym(),'hyp'),xne)
const prove=have(eq(xe,c),specX,have(dvd(xb,c),byContradiction,mp(dvd(a,e),'hyp',forbidden)))
const converse=readPower(a,d,x,dividesThrough(y,x,c,
  apply('power_dvd_of_le',[a,b,d,y,x]),witness(e,specX)))
lemma('pow_dvd_iff_le_of_spec',[a,b,c,d,e],[lt(1,a),neg(eq(c,0)),specified,neg(dvd(a,e))],
  iff(divides,le(b,d)),both(intro(['dne',intro(readPower(a,d,x,readPower(a,b,y,prove)))]),
    intro(gen(y,intro(converse)))))
