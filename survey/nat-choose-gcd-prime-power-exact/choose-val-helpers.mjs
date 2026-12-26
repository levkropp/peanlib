import {helpers as prior} from './divisor-valuation-helpers.mjs'
import {factorization as F} from '../../survey/nat-factorization-range-product-exact/factorization-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,cancel,prev} from '../../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {reverse,forward,pos,iff,dvdLE} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {choose as C} from '../../tools/graphs.mjs'
const [p,n,k,a,b,x,y,e,f,g,h,z,j,l,r]=vars('bcP bcN bcK bcA bcB bcX bcY bcFN bcFX bcFK bcFY bcProd bcJ bcL bcR')
const nNz=nonzero(n,ltLe(0,k,n,pos(k),'hyp'))
const bLeA=unsucc(b,a,change(t=>le(s(b),t),n,s(a),'hyp',change(t=>le(t,n),k,s(b),'hyp','hyp')))
const xNz=nonzero(x,apply('choose_positive',[n,k,x]))
const yNz=nonzero(y,apply('choose_positive',[a,b,y],[bLeA,'hyp']))
const xR=C(s(a),s(b),x)
const xRProof=change(t=>C(t,s(b),x),n,s(a),'hyp',change(t=>C(n,t,x),k,s(b),'hyp','hyp'))
const xy=apply('choose_raise',[a,b,y,x],['hyp',xRProof])
const nYeqXk=via(mul(s(a),y),congr(j,mul(j,y),n,s(a)),mul(x,s(b)),xy,congr(j,mul(x,j),s(b),k,sym()))
const zEqLeft=invoke([j,l,r],[F(mul(n,y),p,j),F(n,p,l),F(y,p,r)],eq(j,add(l,r)),[z,e,h],['hyp','hyp','hyp'],apply('scope_factorization_mul_nonzero',[p,n,y],[nNz,yNz]))
const zEqRight=invoke([j,l,r],[F(mul(x,k),p,j),F(x,p,l),F(k,p,r)],eq(j,add(l,r)),[z,f,g],[change(t=>F(t,p,z),mul(n,y),mul(x,k),nYeqXk,'hyp'),'hyp','hyp'],apply('scope_factorization_mul_nonzero',[p,x,k],[xNz,'hyp']))
const lessResult=change(t=>le(e,t),add(e,h),add(f,g),via(z,sym(zEqLeft),zEqRight),convert(e,add(e,h),add(e,0),add(e,h),plus(e,e,0,h,refl(e),zero(h))))
const prove=obtain(a,eq(n,s(a)),prev(n,nNz),obtain(b,eq(k,s(b)),prev(k),obtain(y,C(a,b,y),use('choose_total',a,b),obtain(h,F(y,p,h),use('scope_factorization_total',y,p),obtain(z,F(mul(n,y),p,z),use('scope_factorization_total',mul(n,y),p),lessResult)))))
lemma('scope_factorization_choose_lower_bound',[p,n,k],[le(k,n),neg(eq(k,0))],every([e,x,f,g],impl(F(n,p,e),C(n,k,x),F(x,p,f),F(k,p,g),le(e,add(f,g)))),gens([e,x,f,g],intros(4,prove)))
export const helpers=[...prior,...[...entries].filter(([id])=>id==='scope_factorization_choose_lower_bound').map(([id,r])=>[id,r.formula,r.script])]
