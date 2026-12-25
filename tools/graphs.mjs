// Definitional abbreviations, never new Peanis primitives. Graphs put
// inputs first and the output last. All variables range over naturals.
import {v,vars,s,add,mul,eq,le,lt,and,conj,imp,impl,ex,exists,all,every} from './calculus.mjs'
import {divides,prime,entry,either} from './sequence.mjs'

export const distance=(x,y,z)=>either(eq(add(x,z),y),eq(add(y,z),x))
export const sub=(x,y,z)=>and(imp(le(y,x),eq(add(y,z),x)),imp(le(x,y),eq(z,0)))
export const pred=(x,z)=>sub(x,1,z)
const ordered=(a,b,x,y,z)=>and(imp(le(a,b),eq(z,x)),imp(le(b,a),eq(z,y)))
export const minimum=(x,y,z)=>ordered(x,y,x,y,z)
export const maximum=(x,y,z)=>ordered(x,y,y,x,z)
export const even=n=>{
  const k=v('half')
  return ex(k,eq(n,add(k,k)))
}
export const odd=n=>{
  const k=v('half')
  return ex(k,eq(n,add(mul(2,k),1)))
}
export const division=(n,m,q,r)=>and(lt(r,m),eq(add(mul(m,q),r),n))
export const quotient=(n,m,q)=>{
  const r=v('remainder')
  return and(imp(eq(m,0),eq(q,0)),imp(lt(0,m),ex(r,division(n,m,q,r))))
}
export const remainder=(n,m,r)=>{
  const q=v('quotient')
  return and(imp(eq(m,0),eq(r,n)),imp(lt(0,m),and(lt(r,m),ex(q,eq(add(mul(m,q),r),n)))))
}
// Balanced multiples also give equality when the modulus is zero.
export const modEq=(m,a,b)=>{
  const [u,w]=vars('leftMultiple rightMultiple')
  return exists([u,w],eq(add(a,mul(m,u)),add(b,mul(m,w))))
}
export const coprime=(a,b)=>{
  const d=v('divisor')
  return all(d,impl(divides(d,a),divides(d,b),eq(d,1)))
}
export const gcd=(a,b,g)=>{
  const d=v('divisor')
  return conj(divides(g,a),divides(g,b),all(d,impl(divides(d,a),divides(d,b),divides(d,g))))
}
export const lcm=(a,b,l)=>{
  const m=v('multiple')
  return conj(divides(a,l),divides(b,l),all(m,impl(divides(a,m),divides(b,m),divides(l,m))))
}
export const sqrt=(a,r)=>and(le(mul(r,r),a),lt(a,mul(s(r),s(r))))

// Primitive recurrences use the same finite beta tables as the library.
// A graph used in a proposed target is not a theorem of totality.
export function recurrence(n,z,initial,next){
  const [a,b,i,x]=vars('code stride index value')
  return exists([a,b],conj(entry(a,b,0,initial),
    every([i,x],impl(lt(i,n),entry(a,b,i,x),next(i,x,y=>entry(a,b,s(i),y)))),entry(a,b,n,z)))
}
export const power=(a,n,z)=>recurrence(n,z,1,(_,x,write)=>write(mul(x,a)))
export const factorial=(n,z)=>recurrence(n,z,1,(i,x,write)=>write(mul(s(i),x)))
export const fib=(n,z)=>{
  const [a,b,i,x,y]=vars('code stride index previous current')
  return exists([a,b],conj(entry(a,b,0,0),entry(a,b,1,1),
    every([i,x,y],impl(lt(s(i),n),entry(a,b,i,x),entry(a,b,s(i),y),entry(a,b,s(s(i)),add(x,y)))),
    entry(a,b,n,z)))
}
export const choose=(n,k,z)=>{
  const [r,x,y,w]=vars('difference numerator left right')
  return and(imp(lt(n,k),eq(z,0)),imp(le(k,n),exists([r,x,y,w],conj(
    eq(add(k,r),n),factorial(n,x),factorial(k,y),factorial(r,w),eq(mul(mul(y,w),z),x)))))
}
// All four abbreviations are natural-number graphs. They use the
// existing choose graph, including its zero value off the triangle.
export const centralBinom=(n,z)=>choose(mul(2,n),n,z)
export const multichoose=(n,k,z)=>{
  const row=v('row')
  return ex(row,and(sub(add(n,k),1,row),choose(row,k,z)))
}
const orderedSelections=(pick,n,k,z)=>{
  const [f,y]=vars('orders selections')
  return exists([f,y],conj(factorial(k,f),pick(n,k,y),eq(z,mul(f,y))))
}
export const descFactorial=(n,k,z)=>orderedSelections(choose,n,k,z)
export const ascFactorial=(n,k,z)=>orderedSelections(multichoose,n,k,z)
export const totient=(n,z)=>recurrence(n,z,0,(i,x,write)=>and(
  imp(coprime(n,i),write(s(x))),imp(['not',coprime(n,i)],write(x))))
export const log=(b,n,z)=>{
  const t=v('power')
  return conj(imp(le(b,1),eq(z,0)),imp(eq(n,0),eq(z,0)),impl(lt(1,b),lt(0,n),
    ex(t,conj(power(b,z,t),le(t,n),lt(n,mul(t,b))))))
}
export const clog=(b,n,z)=>{
  const [r,t]=vars('previous power')
  return conj(imp(le(b,1),eq(z,0)),imp(le(n,1),eq(z,0)),impl(lt(1,b),lt(1,n),
    exists([r,t],conj(eq(s(r),z),power(b,r,t),lt(t,n),le(n,mul(t,b))))))
}
export const log2=(n,z)=>log(2,n,z)

export const graphs={sub,pred,dist:distance,min:minimum,max:maximum,mod:remainder,div:quotient,
  gcd,lcm,sqrt,pow:power,factorial,fib,choose,totient,log,clog,log2,
  centralBinom,multichoose,ascFactorial,descFactorial}
export const predicates={dvd:divides,prime,modEq,coprime,even,odd}
