import {vars,s,add,eq,le,impl,all,intro,mp,via,lemma,apply,invoke} from './calculus.mjs'
import {trans,opposite,weaken} from './order.mjs'
import {factorial as F} from './graphs.mjs'
import {divides as dvd,prime as Pr} from './sequence.mjs'
import {addRightCan,dvdLE} from './divisibility.mjs'
import {bound} from './prime.mjs'
import {withPrime} from './prime-divisors.mjs'
import {factNz} from './fact.mjs'

// Any least prime above a threshold lies within a finite interval.
// This lemma assumes a candidate. It neither invokes nor asserts
// existence of an unbounded prime. Its certificate supplies the bound
// for recovering a witness from the separate negative existence proof.
const [n,p,x,q,t]=vars('threshold candidate factorial divisor other')
const least=all(q,impl(Pr(q),le(n,q),le(p,q)))
const successor=add(x,1)
const notOne=intro(mp(eq(x,0),factNz(n,x),addRightCan(x,0,1,via(1,'hyp','ring'))))
const inFact=invoke([t],[F(n,t)],dvd(q,t),[x],[],
  apply('nat_dvd_factorial',[q,n],[weaken(1,q,bound(q))]))
const tooSmall=intro(mp(dvd(q,1),apply('nat_prime_not_dvd_one',[q]),
  apply('dvd_remove_left',[q,x,1],[inFact])))
const pLeQ=invoke([t],[Pr(t),le(n,t)],le(p,t),[q],['hyp',opposite(q,n,tooSmall)])
const qLe=dvdLE(q,successor,'hyp',intro(mp(eq(s(x),0),['nz',x],via(successor,'ring','hyp'))))
lemma('least_prime_le_factorial_succ',[n,p,x],[Pr(p),le(n,p),least,F(n,x)],le(p,successor),
  withPrime(successor,q,trans(p,q,successor,pLeQ,qLe),notOne))
