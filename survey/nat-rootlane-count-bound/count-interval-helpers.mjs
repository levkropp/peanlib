import {helpers as prior,primeCountingBelow as B} from './count-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,cancel} from '../../tools/order.mjs'
import {prime as Pr} from '../../tools/sequence.mjs'
import {coprime as C,totient as T,quotient as Q} from '../../tools/graphs.mjs'
import {coprimeCount as H} from '../../tools/count-graph.mjs'
import {countAt,countsAgree} from '../../tools/counting.mjs'
import {ifHit,countMono} from '../../tools/totient.mjs'
import {pos} from '../../tools/divisibility.mjs'
import {flipC} from '../../tools/coprime.mjs'
const [a,k,n,l,x,y,u,w,t,z,vv,q,j,i,r]=vars('pcMod pcStart pcLen pcI pcP0 pcP1 pcC0 pcC1 pcPhi pcOldP pcOldC pcQuot pcJ pcI2 pcR')
const totalB=(n,x,body)=>obtain(x,B(n,x),use('scope_prime_count_total',n),body)
const sameB=(n,x,y,p='hyp',q='hyp')=>{const [i,u,w]=vars('sameN sameL sameR');return invoke([i,u,w],[B(i,u),B(i,w)],eq(u,w),[n,x,y],[p,q],use('scope_prime_count_unique'))}
const end=add(k,l)
const countBound=l=>every([y,w],impl(B(add(k,l),y),H(a,add(k,l),w),le(add(y,u),add(x,w))))
const nextB=change(t=>B(t,y),add(k,s(l)),s(end),'ring','hyp')
const nextH=change(t=>H(a,t,w),add(k,s(l)),s(end),'ring','hyp')
const baseB=sameB(k,y,x,change(t=>B(t,y),add(k,0),k,'ring','hyp'),'hyp')
const baseH=countsAgree(a,k,w,u,change(t=>H(a,t,w),add(k,0),k,'ring','hyp'),'hyp')
const deltaBase=gens([y,w],intros(2,fromEq(add(y,u),add(x,w),via(add(x,u),congr(j,add(j,u),y,x,baseB),congr(j,add(x,j),u,w,sym(baseH))))))
const ih=invoke([j,i],[B(end,j),H(a,end,i)],le(add(j,u),add(x,i)),[z,vv])
const hitPred=flipC(end,a,apply('nat_coprime_of_lt_prime',[a,end],['hyp',ltLe(a,k,end,'hyp',convert(k,end,add(k,0),add(k,l),plus(k,k,0,l,refl(k),zero(l)))),'hyp']))
const stepHitB=mp(Pr(end),left(imp(neg(Pr(end)),eq(y,z)),apply('scope_prime_count_at_succ',[end,z,y],['hyp',nextB])))
const stepMissB=mp(neg(Pr(end)),right(imp(Pr(end),eq(y,s(z))),apply('scope_prime_count_at_succ',[end,z,y],['hyp',nextB])))
const stepHitH=ifHit(a,end,vv,w,hitPred,'hyp',nextH)
const leHit=change(j=>le(add(j,u),add(x,w)),s(z),y,sym(stepHitB),change(j=>le(add(s(z),u),add(x,j)),s(vv),w,sym(stepHitH),convert(add(s(z),u),add(x,s(vv)),s(add(z,u)),s(add(x,vv)),succLe(add(z,u),add(x,vv),ih))))
const Hmono=countMono(a,end,s(end),vv,w,use('le_succ',end),'hyp',nextH)
const leMiss=change(j=>le(add(j,u),add(x,w)),z,y,sym(stepMissB),trans(add(z,u),add(x,vv),add(x,w),ih,plus(x,x,vv,w,refl(x),Hmono)))
const deltaStep=gens([y,w],intros(2,totalB(end,z,countAt(a,end,vv,cases(le(add(y,u),add(x,w)),Pr(end),leHit,leMiss)))))
lemma('scope_prime_count_coprime_interval',[a,k,x,u],[neg(eq(a,0)),lt(a,k),B(k,x),H(a,k,u)],all(l,countBound(l)),induct(l,deltaBase,deltaStep))
const block=n=>H(a,add(k,mul(a,n)),add(u,mul(t,n)))
const blockBase=change(j=>H(a,j,add(u,mul(t,0))),k,add(k,mul(a,0)),'ring',change(j=>H(a,k,j),u,add(u,mul(t,0)),'ring','hyp'))
const blockNext=invoke([j,i],[H(a,j,i)],H(a,add(a,j),add(t,i)),[add(k,mul(a,n)),add(u,mul(t,n))],[ 'hyp'],apply('coprime_count_period',[a,t]))
const blockStep=change(j=>H(a,j,add(u,mul(t,s(n)))),add(a,add(k,mul(a,n))),add(k,mul(a,s(n))),'ring',change(j=>H(a,add(a,add(k,mul(a,n))),j),add(t,add(u,mul(t,n))),add(u,mul(t,s(n))),'ring',blockNext))
lemma('scope_prime_count_coprime_blocks',[a,k,t,u],[T(a,t),H(a,k,u)],all(n,block(n)),induct(n,blockBase,blockStep))
const qUpper=apply('quotient_upper',[n,a,q],[pos(a),'hyp'])
const lengthLe=plus(k,k,n,mul(a,s(q)),refl(k),weaken(n,mul(a,s(q)),qUpper))
const fullBlock=invoke([j],[],block(j),[s(q)],[],apply('scope_prime_count_coprime_blocks',[a,k,t,u]))
const copLe=countMono(a,add(k,n),add(k,mul(a,s(q))),w,add(u,mul(t,s(q))),lengthLe,'hyp',fullBlock)
const deltaAt=invoke([j,i,r],[B(add(k,j),i),H(a,add(k,j),r)],le(add(i,u),add(x,r)),[n,y,w],['hyp','hyp'],apply('scope_prime_count_coprime_interval',[a,k,x,u]))
const sumLe=trans(add(y,u),add(x,w),add(x,add(u,mul(t,s(q)))),deltaAt,plus(x,x,w,add(u,mul(t,s(q))),refl(x),copLe))
const cancelU=cancel(y,add(x,mul(t,s(q))),u,convert(add(y,u),add(add(x,mul(t,s(q))),u),add(y,u),add(x,add(u,mul(t,s(q)))),sumLe))
const result=change(r=>le(y,r),add(x,mul(t,s(q))),add(x,mul(t,add(q,1))),'ring',cancelU)
lemma('scope_prime_count_linear_bound',[a,k,n],[neg(eq(a,0)),lt(a,k)],every([y,x,t,q],impl(B(add(k,n),y),B(k,x),T(a,t),Q(n,a,q),le(y,add(x,mul(t,add(q,1)))))),gens([y,x,t,q],intros(4,countAt(a,k,u,countAt(a,add(k,n),w,result)))))
export const helpers=[...prior,...[...entries].filter(([id])=>/^scope_prime_count_(coprime_interval|coprime_blocks|linear_bound)$/.test(id)).map(([id,r])=>[id,r.formula,r.script])]


