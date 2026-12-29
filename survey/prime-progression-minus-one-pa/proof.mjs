// Closed first-order PA infinitude in residue -1 mod 3, 4 and 6.
// All finite residue cases are emitted as checked PA derivations.
import '../../tools/proofs.mjs'
import {entries,v,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,request,use,apply,have,invoke,induct,spec,cases,absurd,congr} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M,division as Div,factorial as Fact} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,change,weaken,strict,ne,conflict,posSucc,ltLe,leLt,succLe,unsucc,notLt,posMul,posPred,notLe} from '../../tools/order.mjs'
import {msym,mtrans} from '../../tools/modular.mjs'
import {forward,dvdLE,reverse} from '../../tools/divisibility.mjs'
import {strongInduction} from '../../tools/prime-divisors.mjs'
import {dividesThrough,selfDvd} from '../../tools/euclid.mjs'
import {factorLeft,factorRight,mulDivides} from '../../tools/scaling.mjs'
import {bound,primeNu,nonunit} from '../../tools/prime.mjs'
import {readFact} from '../../tools/recursion.mjs'
import {factPos} from '../../tools/fact.mjs'
import fs from 'node:fs'
const [m,n,r,a,b,x,y,q,t,p,u,w,z]=vars('m n r a b x y q t p u w z')
const numLe=(a,b)=>witness(b-a,'ring')
const numLt=(a,b)=>witness(b-a-1,'ring')
const contradictionEq=(i,j,p='hyp')=>i<j?mp(eq(i,j),ne(i,j,numLt(i,j)),p):mp(eq(j,i),ne(j,i,numLt(j,i)),sym(p))
const divParts=(n,m,q,r)=>[lt(r,m),eq(add(mul(m,q),r),n)]
const reduced=(m,n,q,r)=>change(z=>M(m,z,r),add(mul(m,q),r),n,'hyp',use('nat_mod_eq_modulus_mul_add',m,q,r))
const reach=(m,n,q,r,i)=>change(z=>M(m,n,z),r,i,'hyp',reduced(m,n,q,r))
const readDiv=(n,m,q,r,body,positive)=>obtainAll([q,r],Div(n,m,q,r),apply('division_total',[n,m],[positive]),unpack(divParts(n,m,q,r),'hyp',body))
// The canonical representative r<m of any number congruent to r is <= the number.
{
 const [j,k]=vars('repQuot repRemainder')
 const same=mtrans(m,k,n,r,msym(m,n,k,reduced(m,n,j,k)),'hyp')
 const eqRep=apply('nat_mod_eq_eq_of_lt_of_lt',[m,k,r],[same,'hyp','hyp'])
 const result=have(eq(k,r),eqRep,witness(mul(m,j),via(add(mul(m,j),r),'ring',add(mul(m,j),k),congr(z,add(mul(m,j),z),r,k,sym()),'hyp')))
 lemma('scope_progression_representative_le',[m,n,r],[lt(r,m),M(m,n,r)],le(r,n),readDiv(n,m,j,k,result,leLt(0,r,m,zero(r),'hyp')))
}
// A literal finite split over every residue 0 ... m-1. The final case
// when all have been excluded contradicts the checked bound r<m.
function finiteCases(r,m,goal,at,i=0){
 if(i===m)return absurd(conflict(r,m,'hyp','hyp'))
 return cases(goal,eq(r,i),at(i),
  have(le(i+1,r),strict(i,r,i===0?zero(r):'hyp',intro(mp(eq(r,i),'hyp',sym()))),finiteCases(r,m,goal,at,i+1)))
}
function declare(k){
 const R=k-1,tag='scope_prime_minus_one_mod_'+k
 const residue=n=>M(k,n,R)
 const target=either(residue(a),residue(b))
 // If neither factor has residue -1, the explicit residue pair cannot
 // multiply to -1 modulo 3, 4 or 6. No untrusted arithmetic oracle.
 const useCase=(i,j)=>{
  const ma=reach(k,a,q,x,i),mb=reach(k,b,t,y,j)
  if(i===R)return absurd(mp(residue(a),'hyp',ma))
  if(j===R)return mb
  const prod=i*j,rem=prod%k,quo=Math.floor(prod/k)
  if(rem===R)throw Error('unexpected non-target pair')
  const product=apply('nat_mod_eq_mul',[k,a,i,b,j],[ma,mb])
  const productNumeric=change(z=>M(k,mul(a,b),z),mul(i,j),prod,'ring',product)
  const congrProd=mtrans(k,prod,mul(a,b),R,msym(k,mul(a,b),prod,productNumeric),'hyp')
  const reducedProd=change(z=>M(k,z,rem),add(mul(k,quo),rem),prod,'ring',use('nat_mod_eq_modulus_mul_add',k,quo,rem))
  const congrRem=mtrans(k,rem,prod,R,msym(k,prod,rem,reducedProd),congrProd)
  const impossible=apply('nat_mod_eq_eq_of_lt_of_lt',[k,rem,R],[congrRem,numLt(rem,k),numLt(R,k)])
  return absurd(contradictionEq(rem,R,impossible))
 }
 const split=readDiv(a,k,q,x,readDiv(b,k,t,y,finiteCases(x,k,residue(b),i=>finiteCases(y,k,residue(b),j=>useCase(i,j))),numLt(0,k)),numLt(0,k))
 lemma(tag+'_product',[a,b],[residue(mul(a,b))],target,intro(split))

 // Every such number has an actual prime divisor in this same residue class,
 // by strong induction on n; composite factorization has two smaller factors.
 const pf=(n,p)=>conj(Pr(p),dvd(p,n),residue(p))
 const some=n=>{const p=v('primeDiv');return ex(p,pf(n,p))}
 const property=n=>imp(residue(n),some(n))
 const step=(n,ih)=>{
  const [d,e,u]=vars('factorA factorB prime')
  const gt=trans(2,R,n,numLe(2,R),apply('scope_progression_representative_le',[k,n,R],[numLt(R,k),'hyp']))
  const composite=forward(neg(Pr(n)),exists([d,e],conj(lt(d,n),lt(e,n),eq(mul(d,e),n))),apply('nat_not_prime_iff_exists_mul_eq',[n],[gt]))
  const factorResidue=change(z=>residue(z),n,mul(d,e),sym(),'hyp')
  const residueSplit=apply(tag+'_product',[d,e],[factorResidue])
  const leftLift=obtain(u,pf(d,u),mp(residue(d),ih(d,'hyp'),'hyp'),
   unpack([Pr(u),dvd(u,d),residue(u)],'hyp',witness(u,pack('hyp',dividesThrough(u,d,n,'hyp',change(z=>dvd(d,z),mul(d,e),n,'hyp',factorLeft(d,e))),'hyp'))))
  const rightLift=obtain(u,pf(e,u),mp(residue(e),ih(e,'hyp'),mp(neg(residue(d)),residueSplit)),
   unpack([Pr(u),dvd(u,e),residue(u)],'hyp',witness(u,pack('hyp',dividesThrough(u,e,n,'hyp',change(z=>dvd(e,z),mul(d,e),n,'hyp',factorRight(d,e))),'hyp'))))
  return intro(cases(some(n),Pr(n),witness(n,pack('hyp',selfDvd(n),'hyp')),
    obtainAll([d,e],conj(lt(d,n),lt(e,n),eq(mul(d,e),n)),composite,unpack([lt(d,n),lt(e,n),eq(mul(d,e),n)],'hyp',
       cases(some(n),residue(d),leftLift,rightLift)))))
 }
 lemma(tag+'_prime_divisor',[],[],all(n,property(n)),strongInduction(property,step))

 // Euclid construction: t=k*(n!-1)+(k-1); t+1=k*n!.
 // A prime divisor in the target residue cannot be <=n, since then it
 // would divide both t and t+1, contradicting prime_not_dvd_one.
 const [f,h,N,p]=vars('factorial predecessor candidate prime')
 const t0=add(mul(k,h),R)
 const candidateResidue=use('nat_mod_eq_modulus_mul_add',k,h,R)
 const targetPrime=ex(p,conj(lt(n,p),Pr(p),residue(p)))
 const localPrime=mp(residue(t0),use(tag+'_prime_divisor',t0),candidateResidue)
 const factDvd=invoke([w],[Fact(n,w)],dvd(p,w),[f],['hyp'],apply('nat_dvd_factorial',[p,n],[weaken(1,p,bound(p)),'hyp']))
 const bigDvd=change(z=>dvd(p,z),mul(f,k),s(t0),
  via(mul(k,f),'ring',mul(k,s(h)),congr(z,mul(k,z),f,s(h),'hyp'),'ring'),mulDivides(p,f,k,factDvd))
 const bothDvd=change(z=>dvd(p,z),s(t0),add(t0,1),'ring',bigDvd)
 const noSmall=intro(mp(dvd(p,1),apply('nat_prime_not_dvd_one',[p]),apply('dvd_remove_left',[p,t0,1],['hyp',bothDvd])))
 const larger=notLe(p,n,noSmall)
 const body=readFact(n,f,obtain(h,eq(f,s(h)),posPred(f,factPos(n,f,'hyp')),
  obtain(p,pf(t0,p),localPrime,unpack([Pr(p),dvd(p,t0),residue(p)],'hyp',witness(p,pack(larger,'hyp','hyp'))))))
 lemma(tag+'_infinite',[],[],all(n,targetPrime),gen(n,body))
 return [tag+'_product',tag+'_prime_divisor',tag+'_infinite']
}
const ids=[3,4,6].flatMap(declare)
lemma('scope_prime_minus_one_mod_3_4_6_bundle',[],[],conj(...ids.map(n=>entries.get(n).formula)),pack(...ids.map(n=>use(n))))
const out='survey/prime-progression-minus-one-pa'
fs.writeFileSync(out+'/plan.json',JSON.stringify(request('scope_prime_minus_one_mod_3_4_6_bundle')))

