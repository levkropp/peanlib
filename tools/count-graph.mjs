// Count the entries i < length satisfying a fixed arithmetic formula.
// This is a formula builder. The predicate parameter is replaced before
// serialization, leaving only number quantifiers in a PA request.
import {s,and,imp,neg} from './calculus.mjs'
import {recurrence,coprime} from './graphs.mjs'

export const count=(P,length,z)=>recurrence(length,z,0,(i,x,write)=>and(
  imp(P(i),write(s(x))),imp(neg(P(i)),write(x))))
export const coprimeCount=(n,length,z)=>count(i=>coprime(n,i),length,z)
