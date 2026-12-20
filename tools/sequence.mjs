// Primitive notation for divisibility, primality and Gödel β arrays.
import {vars,v,s,add,mul,eq,lt,le,neg,imp,and,conj,all,exists,ex,lower} from './calculus.mjs'
export const either=(p,q)=>imp(neg(p),q)
export function divides(d,n){
  const q=v('factor')
  return ex(q,eq(mul(d,q),n))
}
export function prime(p){
  const a=v('divisor')
  return and(lt(1,p),all(a,imp(divides(a,p),either(eq(a,1),eq(a,p)))))
}
export const modulus=(b,i)=>s(mul(s(i),b))
export const decomposition=(a,m,x,q)=>eq(a,add(mul(q,m),x))
export function entry(a,b,i,x){
  const q=v('quotient'),m=modulus(b,i)
  return and(lt(x,m),ex(q,decomposition(a,m,x,q)))
}
export const cells=(a,b)=>(i,x)=>entry(a,b,i,x)
export function sequence(body){
  const [a,b]=vars('code stride')
  return exists([a,b],body(cells(a,b)))
}
