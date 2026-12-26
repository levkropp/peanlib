import {Coeff} from './bernoulli-coeff.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {sum,summation,uniqueSum,peel} from '../tools/sums.mjs'
import {appendCode,prefix,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
const [a,b,A,B,n,l,i,j,x,y,u,w,p,q,z,r,c,e,sx,sy]=vars('code stride newCode newStride row length i j x y coeff otherCoeff p q z r sumCode sumStride sx sy')
export const Term=(a,b,n,i,z)=>{const [x,c]=vars('x c');return exists([x,c],conj(entry(a,b,i,x),Coeff(n,i,c),eq(z,mul(c,x))))}
const parts=(a,b,n,i,z,x,c)=>[entry(a,b,i,x),Coeff(n,i,c),eq(z,mul(c,x))]
lemma('bernoulli_term_total',[a,b,n,i],[],ex(z,Term(a,b,n,i,z)),
 obtain(x,entry(a,b,i,x),readEntry(a,b,i),obtain(u,Coeff(n,i,u),apply('bernoulli_coeff_total',[n,i]),
 witness(mul(u,x),witnesses([x,u],pack('hyp','hyp','rfl'))))))
const ps=parts(a,b,n,i,z,x,u),qs=parts(a,b,n,i,r,y,w)
lemma('bernoulli_term_unique',[a,b,n,i,z,r],[Term(a,b,n,i,z),Term(a,b,n,i,r)],eq(z,r),
 obtainAll([x,u],conj(...ps),'hyp',unpack(ps,'hyp',obtainAll([y,w],conj(...qs),'hyp',unpack(qs,'hyp',
 via(mul(u,x),'hyp',mul(w,y),rw(u,w,apply('bernoulli_coeff_unique',[n,i,u,w]),rw(x,y,sameEntry(a,b,i,x,y),'ring')),sym()))))))
const P=(i,z)=>Term(a,b,n,i,z)
summation('bernoulli_fold',[a,b,n],P,i=>apply('bernoulli_term_total',[a,b,n,i]),(i,x,y)=>apply('bernoulli_term_unique',[a,b,n,i,x,y]))
export const Sum=(a,b,n,l,z)=>sum((i,x)=>Term(a,b,n,i,x),l,z)
const oldTerm=Term(a,b,n,i,z),newTerm=Term(A,B,n,i,z)
const termForward=obtainAll([x,u],conj(...ps),'hyp',unpack(ps,'hyp',witnesses([x,u],pack(copyEntry(a,b,A,B,l,i,x),'hyp','hyp'))))
const newParts=parts(A,B,n,i,z,x,u)
const termBack=obtainAll([x,u],conj(...newParts),'hyp',unpack(newParts,'hyp',witnesses([x,u],pack(readBack(a,b,A,B,l,i,x),'hyp','hyp'))))
lemma('bernoulli_term_prefix_forward',[a,b,A,B,n,l,i,z],[prefix(a,b,A,B,l),lt(i,l),oldTerm],newTerm,termForward)
lemma('bernoulli_term_prefix_back',[a,b,A,B,n,l,i,z],[prefix(a,b,A,B,l),lt(i,l),newTerm],oldTerm,termBack)
const Row=(a,b,n,c,e,i)=>{const [x,y]=vars('part value');return exists([x,y],conj(entry(c,e,i,x),Term(a,b,n,i,y),entry(c,e,s(i),add(x,y))))}
const Rule=(a,b,n,c,e,l)=>{const i=v('position');return all(i,imp(lt(i,l),Row(a,b,n,c,e,i)))}
const sumParts=(a,b,n,c,e,l,z)=>[entry(c,e,0,0),entry(c,e,l,z),Rule(a,b,n,c,e,l)]
const sumRow=(a,b,n,c,e,l,i)=>invoke([j],[lt(j,l)],Row(a,b,n,c,e,j),[i])
const rowFields=(a,b,n,c,e,i,sx,sy)=>[entry(c,e,i,sx),Term(a,b,n,i,sy),entry(c,e,s(i),add(sx,sy))]
const sumSide=(from,to,back)=>gens([i],intro(obtainAll([sx,sy],conj(...rowFields(...from,n,c,e,i,sx,sy)),sumRow(...from,n,c,e,l,i),
 unpack(rowFields(...from,n,c,e,i,sx,sy),'hyp',
 witnesses([sx,sy],pack('hyp',apply('bernoulli_term_prefix_'+(back?'back':'forward'),[a,b,A,B,n,r,i,sy],['hyp',ltLe(i,l,r,'hyp','hyp'),'hyp']),'hyp'))))))
const sumForward=obtainAll([c,e],conj(...sumParts(a,b,n,c,e,l,z)),'hyp',unpack(sumParts(a,b,n,c,e,l,z),'hyp',witnesses([c,e],pack('hyp','hyp',sumSide([a,b],[A,B],false)))))
const sumBack=obtainAll([c,e],conj(...sumParts(A,B,n,c,e,l,z)),'hyp',unpack(sumParts(A,B,n,c,e,l,z),'hyp',witnesses([c,e],pack('hyp','hyp',sumSide([A,B],[a,b],true)))))
lemma('bernoulli_sum_prefix_forward',[a,b,A,B,n,r,l,z],[prefix(a,b,A,B,r),le(l,r),Sum(a,b,n,l,z)],Sum(A,B,n,l,z),sumForward)
lemma('bernoulli_sum_prefix_back',[a,b,A,B,n,r,l,z],[prefix(a,b,A,B,r),le(l,r),Sum(A,B,n,l,z)],Sum(a,b,n,l,z),sumBack)
