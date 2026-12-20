import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,all,ex,gen,intro,intros,mp,both,witness,via,
  sym,lemma,apply,use,invoke,induct,absurd,cases} from './calculus.mjs'
import {refl,trans,plus,opposite,conflict,ltLe,weaken,convert,change} from './order.mjs'
import {coprime as C,sub,factorial as F,choose as B} from './graphs.mjs'
import {divides as dvd,prime as Pr} from './sequence.mjs'
import {pos,iff,addRightCan,dvdLE} from './divisibility.mjs'
import {readFact} from './recursion.mjs'
import {subEq} from './truncated.mjs'
import {readSub} from './log-division.mjs'
import {dividesThrough} from './euclid.mjs'
import {cancelCoprime} from './scaling.mjs'
import {bound,primeC,primeSplit} from './prime.mjs'
import {withPrime} from './prime-divisors.mjs'
import {zeroFact,peelFact,factNz} from './fact.mjs'
import {chooseProd,chooseAt} from './choose.mjs'

// A prime can divide n! only by dividing some factor. Prove the
// implication for every coded factorial, then use totality to obtain
// the original biconditional.
const [p,n,x,y,w,z,k,r,u,t,i]=vars('p n value previous second coefficient k offset u t i')
const fd=(p,n)=>all(t,imp(F(n,t),dvd(p,t)))
const allFactors=(p,n)=>all(x,impl(F(n,x),dvd(p,x),le(p,n)))
const start=absurd(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),
  change(a=>dvd(p,a),x,1,zeroFact(x),'hyp')))
const inPrevious=primeSplit(p,s(n),y,'hyp',change(a=>dvd(p,a),x,mul(s(n),y),'hyp','hyp'))
const inBound=invoke([u],[F(n,u),dvd(p,u)],le(p,n),[y],['hyp',inPrevious])
const step=peelFact(n,x,y,cases(le(p,s(n)),dvd(p,s(n)),dvdLE(p,s(n),'hyp',['nz',n]),
  trans(p,n,s(n),inBound,use('le_succ',n))))
lemma('prime_factorial_bound',[p],[Pr(p)],all(n,allFactors(p,n)),
  induct(n,gen(x,intros(2,start)),gen(x,intros(2,step))))
const large=(p,n,x,h,e,d)=>invoke([i,t],[F(i,t),dvd(p,t)],le(p,i),[n,x],[e,d],
  apply('prime_factorial_bound',[p],[h]))
const inFact=(p,n,x,h,e,d)=>invoke([t],[F(n,t)],dvd(p,t),[x],[d],
  apply('nat_dvd_factorial',[p,n],[weaken(1,p,bound(p,h)),e]))
lemma('nat_prime_dvd_factorial',[n,p],[Pr(p)],iff(fd(p,n),le(p,n)),
  both(intro(readFact(n,x,large(p,n,x,'hyp','hyp',invoke([t],[F(n,t)],dvd(p,t),[x])))),
    intro(gen(x,intro(inFact(p,n,x))))))
const small=(p,n,x,h,e,d)=>primeC(p,x,h,intro(conflict(n,p,e,large(p,n,x,h,d))))
lemma('nat_prime_coprime_factorial_of_lt',[p,n],[Pr(p),lt(n,p)],all(x,imp(F(n,x),C(p,x))),
  gen(x,intro(small(p,n,x))))
// Euclid's construction. No prime dividing n!+1 can be at most n.
const successor=add(x,1)
const noSmall=intro(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),
  apply('dvd_remove_left',[p,x,1],[inFact(p,n,x)])))
const notOne=intro(mp(eq(x,0),factNz(n,x),addRightCan(x,0,1,via(1,'hyp','ring'))))
lemma('nat_exists_infinite_primes',[n],[],ex(p,and(le(n,p),Pr(p))),
  readFact(n,x,withPrime(successor,p,witness(p,both(opposite(p,n,noSmall),'hyp')),notOne)))

// In the identity (k! r!) z = n!, both factors k!, r! are coprime
// to p when k and r are smaller. Two cancellations leave p dividing z.
const relation=chooseProd(n,k,z,r,x,y,w)
const combined=mul(y,w)
const divisibility=change(a=>dvd(p,a),x,mul(combined,z),sym(relation),inFact(p,n,x))
const cancelFirst=change(a=>dvd(p,a),mul(combined,z),mul(mul(z,w),y),'ring',divisibility)
const cancelSecond=cancelCoprime(p,mul(z,w),y,cancelFirst,small(p,k,y))
const result=cancelCoprime(p,z,w,cancelSecond,small(p,r,w))
const evaluate=d=>readFact(n,x,readFact(k,y,readFact(r,w,d)))
lemma('prime_choose_of_sum',[p,k,r,n,z],[Pr(p),lt(k,p),lt(r,p),le(p,n),eq(add(k,r),n),B(n,k,z)],
  dvd(p,z),evaluate(result))
const divides=(n,k)=>chooseAt(n,k,x=>dvd(p,x))
lemma('nat_prime_dvd_choose_add',[p,k,r],[Pr(p),lt(k,p),lt(r,p),le(p,add(k,r))],divides(add(k,r),k),
  gen(z,intro(apply('prime_choose_of_sum',[p,k,r,add(k,r),z],['hyp','hyp','hyp','hyp','rfl']))))
const diff=all(t,imp(sub(n,k,t),lt(t,p)))
const kLe=weaken(k,n,ltLe(k,p,n))
lemma('nat_prime_dvd_choose',[p,k,n],[Pr(p),lt(k,p),diff,le(p,n)],divides(n,k),
  gen(z,intro(readSub(n,k,r,apply('prime_choose_of_sum',[p,k,r,n,z],['hyp','hyp',
    invoke([t],[sub(n,k,t)],lt(t,p),[r]),'hyp',subEq(n,k,r,kLe)])))))
const removed=subEq(p,k,r,weaken(k,p))
const diffLt=convert(s(r),p,add(s(0),r),add(k,r),plus(s(0),k,r,r,pos(k),refl(r)),'ring',removed)
lemma('nat_prime_dvd_choose_self',[p,k],[Pr(p),neg(eq(k,0)),lt(k,p)],divides(p,k),
  apply('nat_prime_dvd_choose',[p,k,p],['hyp','hyp',gen(r,intro(diffLt)),refl(p)]))
const zDivides=witness(combined,via(mul(combined,z),'ring',chooseProd(n,k,z,r,x,y,w,'hyp',subEq(n,k,r))))
const noP=intro(conflict(n,p,'hyp',large(p,n,x,'hyp','hyp',dividesThrough(p,z,x,'hyp',zDivides))))
lemma('nat_prime_coprime_choose_of_lt',[p,k,n],[Pr(p),lt(n,p),le(k,n)],
  chooseAt(n,k,z=>C(p,z)),gen(z,intro(readSub(n,k,r,evaluate(primeC(p,z,'hyp',noP))))))
