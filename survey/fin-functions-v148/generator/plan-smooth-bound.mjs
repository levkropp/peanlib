import '../../../tools/proofs.mjs'
import './smooth-bound-squarefree.mjs'
import './smooth-bound-sf-cover.mjs'
import {entries,v,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,all,every,gen,intro,intros,mp,pack,both,unpack,via,sym,lemma,request,use,apply,have,invoke,congr} from '../../../tools/calculus.mjs'
import {divides as dvd,prime as Pr} from '../../../tools/sequence.mjs'
import {sqrt as Root,division as Div} from '../../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,change,eqLE} from '../../../tools/order.mjs'
import {dvdLE} from '../../../tools/divisibility.mjs'
import {primeNu,nonzero} from '../../../tools/prime.mjs'
import fs from 'node:fs'
const [q,r,M,N,p,t,x,y,d,e,k,k2]=vars('smbq smbr smbM smbN smbp smbt smbx smby smbd smbe smbk smbk2')
const rank=(q,r,N)=>add(mul(q,N),r)
const qNext=times(s(q),M,N,N,'hyp',refl(N))
const addBound=plus(mul(q,N),mul(q,N),s(r),N,refl(mul(q,N)),'hyp')
const boundMiddle=trans(add(mul(q,N),s(r)),mul(s(q),N),mul(M,N),
  change(z=>le(add(mul(q,N),s(r)),z),add(mul(q,N),N),mul(s(q),N),'ring',addBound),qNext)
lemma('smooth_rank_bound',[q,r,M,N],[lt(q,M),lt(r,N)],lt(rank(q,r,N),mul(M,N)),
  change(z=>le(z,mul(M,N)),add(mul(q,N),s(r)),s(rank(q,r,N)),'ring',boundMiddle))
lemma('smooth_rank_injective',[q,r,p,t,N],[lt(r,N),lt(t,N),eq(rank(q,r,N),rank(p,t,N))],and(eq(q,p),eq(r,t)),
  apply('division_unique',[rank(p,t,N),N,q,r,p,t],[
    both('hyp',via(rank(q,r,N),'ring','hyp')),both('hyp','ring')]))
const rootBound=trans(mul(x,x),mul(mul(x,x),d),y,
  change(z=>le(z,mul(mul(x,x),d)),mul(mul(x,x),1),mul(x,x),'ring',times(mul(x,x),mul(x,x),1,d,refl(mul(x,x)),'hyp')),
  fromEq(mul(mul(x,x),d),y,'hyp'))
lemma('smooth_root_bound',[x,d,y,N,t],[lt(0,d),eq(mul(mul(x,x),d),y),le(y,N),Root(N,t)],le(x,t),
  apply('le_sqrt_of_square_le',[N,x,t],[trans(mul(x,x),y,N,rootBound,'hyp'),'hyp']))
const sf=x=>{let k=v("sqvar");return all(k,imp(dvd(mul(k,k),x),eq(k,1)))}
const primeSf=x=>{let k=v("psqvar");return all(k,imp(Pr(k),neg(dvd(mul(k,k),x))))}
const sfPrimeProof=x=>gen(k,intro(intro(mp(eq(k,1),primeNu(k),invoke([k2],[dvd(mul(k2,k2),x)],eq(k2,1),[k],['hyp'])))))
const useCover=(a,b,rule)=>invoke([k],[lt(0,k),primeSf(k),every([k2],impl(Pr(k2),dvd(k2,k),dvd(k2,b)))],dvd(k,b),[a],['hyp',sfPrimeProof(a),rule],use('scope_primorial_sf_cover',b))
const implication=(a,b)=>every([k],impl(Pr(k),dvd(k,a),dvd(k,b)))
lemma('smooth_squarefree_unique',[d,e],[lt(0,d),lt(0,e),sf(d),sf(e),implication(d,e),implication(e,d)],eq(d,e),
  eqLE(d,e,dvdLE(d,e,useCover(d,e,'hyp'),nonzero(e,'hyp')),dvdLE(e,d,useCover(e,d,'hyp'),nonzero(d,'hyp'))))
const ids=['scope_squarefree_decomp_pos','smooth_squarefree_unique','smooth_root_bound','smooth_rank_bound','smooth_rank_injective','beta_append','finite_injection_size']
const f=ids.map(id=>entries.get(id).formula)
const conj=f.reduceRight((b,a)=>and(a,b))
lemma('scope_smooth_card_bound_arith',[],[],conj,pack(...ids.map(id=>use(id))))
const req=request('scope_smooth_card_bound_arith')
fs.mkdirSync('.work/smooth-bound-build',{recursive:true});fs.writeFileSync('.work/smooth-bound-build/plan.json',JSON.stringify(req))
console.log('proof bytes',JSON.stringify(req).length,'lemmas',req[2]?.length)






