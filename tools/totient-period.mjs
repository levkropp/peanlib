import {vars,v,s,add,mul,eq,le,imp,impl,and,all,every,gen,gens,intro,intros,mp,both,unpack,
  sym,lemma,apply,use,have,spec,invoke,induct,cases} from './calculus.mjs'
import {zero,trans,succLe,change} from './order.mjs'
import {coprime as C,even as E,totient as T} from './graphs.mjs'
import {divides as dvd,prime as Pr} from './sequence.mjs'
import {iff,forward,reverse} from './divisibility.mjs'
import {commonOne} from './euclid.mjs'
import {factorLeft,factorRight} from './scaling.mjs'
import {flipC} from './coprime.mjs'
import {evenDvd} from './even.mjs'
import {coprimeCount as H} from './count-graph.mjs'
import {countAt,countsAgree,sameTotient} from './counting.mjs'
import {setLength,setCount,emptyCount,hit,miss,ifHit,ifMiss,countMono} from './totient.mjs'

const [a,b,c,d,m,n,k,x,y,u,w,t]=vars('a b c d multiplier number k value other u w t')
const product=mul(a,b)
const factorCommon=apply('nat_coprime_of_dvd_left',[d,c,a],['hyp',flipC(a,c)])
const dividesB=forward(dvd(d,product),dvd(d,b),
  apply('nat_coprime_dvd_mul_left',[a,b,d],[factorCommon]))
lemma('coprime_product',[a,b,c],[],iff(C(product,c),and(C(a,c),C(b,c))),both(
  intro(both(apply('nat_coprime_of_dvd_left',[a,product,c],[factorLeft(a,b)]),
    apply('nat_coprime_of_dvd_left',[b,product,c],[factorRight(a,b)]))),
  intro(unpack([C(a,c),C(b,c)],'hyp',gen(d,intros(2,commonOne(b,c,d,dividesB)))))))
export const cProduct=(a,b,c,h,e)=>reverse(C(mul(a,b),c),and(C(a,c),C(b,c)),
  use('coprime_product',a,b,c),both(h??'hyp',e??'hyp'))
export const cLeft=(a,b,c,h)=>apply('nat_coprime_of_dvd_left',[a,mul(a,b),c],[factorLeft(a,b),h])
export const cRight=(a,b,c,h)=>apply('nat_coprime_of_dvd_left',[b,mul(a,b),c],[factorRight(a,b),h])
lemma('coprime_period',[n,k],[],iff(C(n,add(n,k)),C(n,k)),both(
  intro(gen(d,intros(2,commonOne(n,add(n,k),d,'hyp',apply('dvd_add',[d,n,k]))))),
  intro(gen(d,intros(2,commonOne(n,k,d,'hyp',apply('dvd_remove_left',[d,n,k])))))))
const shiftC=(n,k,h)=>reverse(C(n,add(n,k)),C(n,k),use('coprime_period',n,k),h)
const unshiftC=(n,k,h)=>forward(C(n,add(n,k)),C(n,k),use('coprime_period',n,k),h)

// A proof builder for all prefixes. A branch receives the old count,
// the induction hypothesis and the truth or falsity of coprimality as
// object-language assumptions. It must establish the stated successor.
export function countInduction(n,P,start,step){
  const [i,j,r,z]=vars('index earlier count result')
  const base=gen(z,intro(change(t=>P(0,t),0,z,
    countsAgree(n,0,0,z,emptyCount(n)),start)))
  const ih=invoke([j],[H(n,i,j)],P(i,j),[r])
  const branch=(yes,x,d)=>change(t=>P(s(i),t),x,z,sym(d),step(i,r,yes))
  const next=gen(z,intro(countAt(n,i,r,have(P(i,r),ih,
    cases(P(s(i),z),C(n,i),branch(true,s(r),ifHit(n,i,r,z)),branch(false,r,ifMiss(n,i,r,z)))))))
  return induct(i,base,next)
}
export const transportCount=(n,k,x,l,y,p,h='ring',e='ring')=>
  setLength(n,k,l,y,h,setCount(n,k,x,y,e,p))
const extend=(k,y)=>H(n,add(n,k),add(x,y))
const nextBlock=(k,y,yes)=>{
  const index=add(n,k),total=add(x,y)
  const next=yes?hit(n,index,total,'hyp',shiftC(n,k)):
    miss(n,index,total,'hyp',intro(mp(C(n,k),'hyp',unshiftC(n,k))))
  return transportCount(n,s(index),yes?s(total):total,add(n,s(k)),add(x,yes?s(y):y),next)
}
lemma('coprime_count_period',[n,x],[T(n,x)],every([k,y],imp(H(n,k,y),extend(k,y))),
  countInduction(n,extend,transportCount(n,n,x,add(n,0),add(x,0),'hyp'),nextBlock))
const extended=invoke([u,w],[H(n,u,w)],extend(u,w),[mul(m,n),mul(m,x)],[],
  apply('coprime_count_period',[n,x]))
lemma('coprime_count_multiple',[n,x],[T(n,x)],all(m,H(n,mul(m,n),mul(m,x))),
  induct(m,transportCount(n,0,0,mul(0,n),mul(0,x),emptyCount(n)),
    transportCount(n,add(n,mul(m,n)),add(x,mul(m,x)),mul(s(m),n),mul(s(m),x),extended)))
export const cycles=(m,n,x,h)=>{
  const i=v('multiple')
  return spec(i,H(n,mul(i,n),mul(i,x)),m,apply('coprime_count_multiple',[n,x],[h]))
}

// When m divides n, no new point is excluded by m*n. Without the
// divisibility hypothesis the inclusion still yields an upper bound.
const mn=mul(m,n)
const match=(k,x)=>H(mn,k,x)
const unchanged=countInduction(n,match,emptyCount(mn),(k,x,yes)=>yes?
  hit(mn,k,x,'hyp',cProduct(m,n,k,apply('nat_coprime_of_dvd_left',[m,n,k]))):
  miss(mn,k,x,'hyp',intro(mp(C(n,k),'hyp',cRight(m,n,k)))))
lemma('coprime_count_of_dvd',[m,n],[dvd(m,n)],every([k,x],imp(H(n,k,x),match(k,x))),unchanged)
export const timesT=(m,n,x,h,e)=>invoke([u,w],[H(n,u,w)],H(mul(m,n),u,w),[mul(m,n),mul(m,x)],
  [cycles(m,n,x,e)],apply('coprime_count_of_dvd',[m,n],[h]))
lemma('totient_factor_dvd',[m,n,x],[dvd(m,n),T(n,x)],T(mn,mul(m,x)),timesT(m,n,x))
const compare=(k,x)=>all(t,imp(H(n,k,t),le(x,t)))
const increase=(k,z,yes)=>{
  const before=invoke([t],[H(n,k,t)],le(z,t),[u])
  const grow=change(t=>le(s(z),t),s(u),y,sym(ifHit(n,k,u,y,cRight(m,n,k))),succLe(z,u,before))
  const stay=trans(z,u,y,before,countMono(n,k,s(k),u,y,use('le_succ',k)))
  return gen(y,intro(countAt(n,k,u,yes?grow:stay)))
}
lemma('coprime_count_factor_le',[m,n],[],every([k,x],imp(H(mn,k,x),compare(k,x))),
  countInduction(mn,compare,gen(y,intro(zero(y))),increase))
lemma('totient_mul_le',[m,n,x,y],[T(n,x),T(mn,y)],le(y,mul(m,x)),
  mp(H(n,mn,mul(m,x)),spec(t,imp(H(n,mn,t),le(y,t)),mul(m,x),
    mp(T(mn,y),use('coprime_count_factor_le',m,n,mn,y))),cycles(m,n,x)))
const phiMul=every([y,x],impl(T(mn,y),T(n,x),eq(y,mul(m,x))))
lemma('nat_totient_mul_of_prime_of_dvd',[m,n],[Pr(m),dvd(m,n)],phiMul,
  gens([y,x],intros(2,sameTotient(mn,y,mul(m,x),'hyp',timesT(m,n,x)))))
lemma('nat_totient_two_mul_of_even',[n],[E(n)],every([y,x],impl(T(mul(2,n),y),T(n,x),eq(y,mul(2,x)))),
  apply('nat_totient_mul_of_prime_of_dvd',[2,n],[use('nat_prime_two'),evenDvd(n)]))
