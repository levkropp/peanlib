import {vars,add,mul,eq,lt,imp,impl,and,all,every,gen,gens,intro,intros,both,via,sym,lemma,
  apply,invoke,cases,congr} from './calculus.mjs'
import {zero,conflict,convert,change,notLe,posSucc,posMul} from './order.mjs'
import {remainder as R,quotient as Q,even} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {pos,iff,forward,reverse} from './divisibility.mjs'
import {readQ,readR,remBound,identity} from './mod-order.mjs'
import {evenDvd,dvdEven} from './even.mjs'
import {toMul,qzero,openQ} from './division.mjs'

// The digit after division by b is obtained by reducing modulo m*b
// first and dividing the residue. Includes the zero divisor convention.
const [a,b,m,x,r,y,q,z,t]=vars('number divisor radix quotient residue digit upper lower variable')
const mb=mul(m,b),combined=add(mul(m,q),y)
const trivial=change(k=>R(k,m,y),0,x,sym(qzero(a,b,x)),
  change(k=>R(0,m,k),0,y,sym(qzero(r,b,y)),
    apply('division_remainder',[0,m,0,0],[both('hyp','ring')])))
const atLeast=toMul(r,b,y,m,'hyp',pos(b))
const reduced=notLe(m,y,intro(conflict(r,mb,remBound(a,mb,r,posMul(m,b,'hyp',pos(b))),
  convert(mb,r,mul(b,m),r,atLeast))))
const remPart=add(mul(b,y),z),big=mul(mb,q)
const divisionEq=via(add(big,remPart),'ring',add(big,r),congr(t,add(big,t),remPart,r),
  identity(a,mb,q,r))
const concat=apply('division_quotient',[a,b,combined,z],[both('hyp',divisionEq)])
const digit=apply('division_remainder',[x,m,q,y],[both(reduced,
  apply('quotient_unique',[a,b,combined,x],[concat]))])
lemma('remainder_of_quotient',[a,b,m,x,r,y],[lt(0,m),Q(a,b,x),R(a,mb,r),Q(r,b,y)],
  R(x,m,y),cases(R(x,m,y),eq(b,0),trivial,
    readQ(a,mb,q,openQ(r,b,y,z,digit,pos(b)))))

const two=mul(2,b)
const divEven=all(x,imp(Q(a,b,x),even(x)))
const test=every([r,y],impl(R(a,two,r),Q(r,b,y),eq(y,0)))
const criterion=apply('remainder_eq_zero_iff_dvd',[x,2,y],
  [apply('remainder_of_quotient',[a,b,2,x,r,y],[posSucc(1)])])
lemma('nat_even_div',[a,b],[],iff(divEven,test),
  both(intro(gens([r,y],intros(2,readQ(a,b,x,reverse(eq(y,0),dvd(2,x),criterion,
    evenDvd(x,invoke([t],[Q(a,b,t)],even(t),[x]))))))),
  intro(gen(x,intro(readR(a,two,r,readQ(r,b,y,dvdEven(x,forward(eq(y,0),dvd(2,x),criterion,
    invoke([q,t],[R(a,two,q),Q(q,b,t)],eq(t,0),[r,y]))))))))))
