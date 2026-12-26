import {helpers as prior} from './prime-power-helpers.mjs'
import {factorization as F,facAt} from '../../survey/nat-factorization-range-product-exact/factorization-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,cancel} from '../../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {reverse,forward,pos,iff,dvdLE} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {withPrime,strongInduction} from '../../tools/prime-divisors.mjs'
const [a,n,p,c,b,q,h,e,f,g,i,w,j,k,l]=vars('flA flN flP flC flB flQ flH flE flF flG flI flW flJ flK flL')
export const primeFacLe=(a,n)=>{const [p,e,f]=vars('prime leftCount rightCount');return all(p,imp(Pr(p),every([e,f],impl(F(a,p,e),F(n,p,f),le(e,f)))))}
const property=a=>{const z=v('secondInput');return imp(neg(eq(a,0)),all(z,impl(neg(eq(z,0)),primeFacLe(a,z),dvd(a,z))))}
const fromLe=(a,n,p,e,f,d='hyp')=>{const [q,u,v]=vars('cmpPrime cmpL cmpR');const after=invoke([q],[Pr(q)],every([u,v],impl(F(a,q,u),F(n,q,v),le(u,v))),[p],['hyp'],d);return invoke([u,v],[F(a,p,u),F(n,p,v)],le(u,v),[e,f],['hyp','hyp'],after)}
const facTotal=(a,p,e,body)=>obtain(e,F(a,p,e),use('scope_factorization_total',a,p),body)
const pDvdN=a=>apply('scope_factorization_dvd_of_pos',[n,p],[gen(f,intro(facTotal(a,p,e,ltLe(0,e,f,invoke([j],[F(a,p,j)],lt(0,j),[e],['hyp'],apply('scope_factorization_pos_of_dvd',[a,p])),fromLe(a,n,p,e,f)))))])
const cNz=a=>intro(mp(eq(a,0),'hyp',via(mul(p,c),sym(),mul(p,0),congr(j,mul(p,j),c,0),'ring')))
const bNz=intro(mp(eq(n,0),'hyp',via(mul(p,b),sym(),mul(p,0),congr(j,mul(p,j),b,0),'ring')))
const cLtA=a=>change(t=>lt(c,t),mul(p,c),a,'hyp',change(t=>lt(t,mul(p,c)),mul(1,c),c,'ring',timesLt(1,p,c,c,bound(p),pos(c,cNz(a)),refl(c))))
const eSum=a=>invoke([j,k,l],[F(mul(p,c),q,j),F(p,q,k),F(c,q,l)],eq(j,add(k,l)),[g,h,e],[change(t=>F(t,q,g),a,mul(p,c),sym(),'hyp'),'hyp','hyp'],apply('scope_factorization_mul_nonzero',[q,p,c],[nonzero(p,weaken(1,p,bound(p))),cNz(a)]))
const fSum=invoke([j,k,l],[F(mul(p,b),q,j),F(p,q,k),F(b,q,l)],eq(j,add(k,l)),[i,h,f],[change(t=>F(t,q,i),n,mul(p,b),sym(),'hyp'),'hyp','hyp'],apply('scope_factorization_mul_nonzero',[q,p,b],[nonzero(p,weaken(1,p,bound(p))),bNz]))
const sumLe=a=>change(t=>le(add(h,e),t),i,add(h,f),fSum,change(t=>le(t,i),g,add(h,e),eSum(a),fromLe(a,n,q,g,i)))
const remainingLe=a=>cancel(e,f,h,convert(add(e,h),add(f,h),add(h,e),add(h,f),sumLe(a)))
const restAllLe=a=>gen(q,intro(gens([e,f],intros(2,facTotal(p,q,h,facTotal(a,q,g,facTotal(n,q,i,remainingLe(a))))))))
const wholeDvd=(a,ih)=>obtain(c,eq(mul(p,c),a),'hyp',obtain(b,eq(mul(p,b),n),pDvdN(a),obtain(w,eq(mul(c,w),b),invoke([j],[neg(eq(j,0)),primeFacLe(c,j)],dvd(c,j),[b],[bNz,restAllLe(a)],mp(neg(eq(c,0)),ih(c,cLtA(a)),cNz(a))),witness(w,via(mul(mul(p,c),w),congr(j,mul(j,w),a,mul(p,c),sym()),mul(p,mul(c,w)),'ring',mul(p,b),congr(j,mul(p,j),mul(c,w),b),'hyp')))))
const main=(a,ih)=>intro(gen(n,intros(2,cases(dvd(a,n),eq(a,1),change(t=>dvd(t,n),1,a,sym(),use('one_divides',n)),withPrime(a,p,wholeDvd(a,ih))))))
lemma('scope_factorization_all_prime_le_implies_dvd',[],[],all(a,property(a)),strongInduction(property,main))
const forwardDvd=gen(p,intro(apply('scope_factorization_le_of_dvd',[p,a,n])))
const backwardsDvd=invoke([j],[neg(eq(j,0)),primeFacLe(a,j)],dvd(a,j),[n],['hyp','hyp'],mp(neg(eq(a,0)),invoke([j],[],property(j),[a],[],use('scope_factorization_all_prime_le_implies_dvd'))))
lemma('scope_factorization_all_prime_le_iff_dvd',[a,n],[neg(eq(a,0)),neg(eq(n,0))],iff(primeFacLe(a,n),dvd(a,n)),both(intro(backwardsDvd),intro(forwardDvd)))
export const facLessAt=(a,b,p)=>{const [e,f]=vars('lessL lessR');return every([e,f],impl(F(a,p,e),F(b,p,f),lt(e,f)))}
const lessBound=(a,b)=>{const p=v('boundedPrime');return ex(p,and(le(p,b),facLessAt(a,b,p)))}
const bNz2=nonzero(n,leLt(0,a,n,zero(a),'hyp'))
const posB=leLt(0,f,e,zero(f),'hyp')
const allPos=gen(j,intro(change(t=>lt(0,t),e,j,apply('scope_factorization_unique',[n,p,e,j]),posB)))
const pDivB=apply('scope_factorization_dvd_of_pos',[n,p],[allPos])
const pLeB=dvdLE(p,n,pDivB,bNz2)
const allLess=gens([j,k],intros(2,change(t=>lt(t,k),f,j,apply('scope_factorization_unique',[a,p,f,j]),change(t=>lt(f,t),e,k,apply('scope_factorization_unique',[n,p,e,k]),'hyp'))))
const noLess=notLt(f,e,intro(mp(lessBound(a,n),'hyp',witness(p,both(pLeB,allLess)))))
const revAll=gen(p,intro(gens([e,f],intros(2,noLess))))
const reverseDiv=forward(primeFacLe(n,a),dvd(n,a),apply('scope_factorization_all_prime_le_iff_dvd',[n,a],[bNz2,'hyp']),revAll)
const boundedExProof=['dne',intro(conflict(a,n,'hyp',dvdLE(n,a,reverseDiv,'hyp')))]
lemma('scope_factorization_exists_lt_bounded',[a,n],[neg(eq(a,0)),lt(a,n)],lessBound(a,n),boundedExProof)
export const helpers=[...prior,...[...entries].filter(([id])=>id.startsWith('scope_factorization_all_prime_le')||id==='scope_factorization_exists_lt_bounded').map(([id,r])=>[id,r.formula,r.script])]

