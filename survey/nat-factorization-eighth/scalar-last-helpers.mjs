import {helpers as prior} from './valuation-div-helpers.mjs'
import {factorization as F,facAt} from './factorization-helpers.mjs'
import {valuation as V} from '../nat-valuation10/valuation-helpers-next.mjs'
import {v,vars,s,add,mul,eq,le,lt,neg,imp,impl,and,all,every,ex,gen,gens,intro,intros,mp,both,obtain,via,sym,lemma,apply,use,entries,invoke,cases,absurd,congr,witness} from '../../tools/calculus.mjs'
import {refl,zero,fromEq,ne,change,weaken,plusLt,strict} from '../../tools/order.mjs'
import {power as P} from '../../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {pos,forward,iff,factor} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {setPower} from '../../tools/power.mjs'
const [p,a,m,n,x,y,e,f,z,r,i,j,l,k,q]=vars('fp fa fm fn fx fy fe ff fz fr fi fj fl fk fq')
const facVal=(a,p,e)=>apply('scope_factorization_value_prime',[a,p,e])
const matchingPowers=every([x,y],impl(P(p,m,x),P(a,n,y),eq(x,y)))
const xeqy=invoke([j,l],[P(p,m,j),P(a,n,l)],eq(j,l),[x,y])
const vBase=invoke([j,l],[P(p,m,j),V(p,j,l)],eq(l,m),[x,f],['hyp','hyp'],apply('scope_valuation_val_base_pow',[p,m],[bound(p)]))
const vPow=invoke([j,l,k],[P(a,n,j),V(p,j,l),V(p,a,k)],eq(l,mul(n,k)),[y,f,e],['hyp',change(t=>V(p,t,f),x,y,xeqy,'hyp'),facVal(a,p,e)],apply('scope_factorization_val_pow',[p,a,n]))
const eqExp=readPower(p,m,x,readPower(a,n,y,obtain(f,V(p,x,f),use('scope_valuation_val_total',p,x),via(f,sym(vBase),vPow))))
lemma('scope_factorization_eq_exponent',[p,a,m,n],[Pr(p),matchingPowers],facAt(a,p,e=>eq(m,mul(n,e))),gen(e,intro(eqExp)))
const eqM=invoke([j],[F(a,p,j)],eq(m,mul(n,j)),[e],['hyp'],apply('scope_factorization_eq_exponent',[p,a,m,n]))
lemma('scope_factorization_dvd_exponent',[p,a,m,n],[Pr(p),matchingPowers],dvd(n,m),obtain(e,F(a,p,e),use('scope_factorization_total',a,p),witness(e,sym(eqM))))
const powDiv=(p,n,k)=>{const j=v('pwr2');return all(j,imp(P(p,k,j),dvd(j,n)))}
const dSucc=gen(y,intro(change(t=>dvd(t,n),x,y,samePower(p,s(e),x,y,setPower(p,add(e,1),s(e),x,'ring'),'hyp'),'hyp')))
const eLeSucc=invoke([j],[F(n,p,j)],le(s(e),j),[e],['hyp'],forward(powDiv(p,n,s(e)),facAt(n,p,j=>le(s(e),j)),apply('scope_factorization_pow_dvd_iff_le',[p,s(e),n]),dSucc))
const succContra=mp(lt(e,e),use('lt_irrefl',e),eLeSucc)
lemma('scope_factorization_pow_succ_false',[n,p],[neg(eq(n,0)),Pr(p)],every([e,x],impl(F(n,p,e),P(p,add(e,1),x),dvd(x,n),'bot')),gens([e,x],intros(3,succContra)))
const valN=add(mul(p,i),r)
const divMul=witness(i,'rfl')
const ndvdN=intro(mp(dvd(p,r),'hyp',apply('dvd_remove_left',[p,mul(p,i),r],[divMul,'hyp'])))
const forwardR=apply('scope_factorization_eq_zero_of_not_dvd',[valN,p],[ndvdN])
const nzN=nonzero(valN,change(t=>lt(t,valN),add(0,0),0,'ring',change(t=>lt(add(0,0),t),add(r,mul(p,i)),valN,'ring',plusLt(0,r,0,mul(p,i),pos(r),zero(mul(p,i))))))
const dN=apply('dvd_add',[p,mul(p,i),r],[divMul,'hyp'])
const posF=apply('scope_factorization_pos_of_dvd',[valN,p],['hyp',nzN,dN])
const backwardR=intro(obtain(e,F(valN,p,e),use('scope_factorization_total',valN,p),mp(lt(e,e),use('lt_irrefl',e),change(t=>lt(t,e),0,e,sym(invoke([j],[F(valN,p,j)],eq(j,0),[e])),invoke([j],[F(valN,p,j)],lt(0,j),[e],['hyp'],posF)))))
lemma('scope_factorization_remainder_eq_zero',[p,r,i],[Pr(p),neg(eq(r,0))],iff(neg(dvd(p,r)),facAt(valN,p,e=>eq(e,0))),both(intro(forwardR),intro(backwardR)))
const dvdPrem=every([e,x],impl(F(n,p,e),P(p,add(e,1),x),dvd(x,n)))
const dvdX=invoke([j,l],[F(n,p,j),P(p,add(j,1),l)],dvd(l,n),[e,x])
const contraX=invoke([j,l],[F(n,p,j),P(p,add(j,1),l),dvd(l,n)],'bot',[e,x],['hyp','hyp',dvdX],apply('scope_factorization_pow_succ_false',[n,p]))
lemma('scope_factorization_pow_succ_imp_false',[n,p],[neg(eq(n,0)),Pr(p),dvdPrem],'bot',obtain(e,F(n,p,e),use('scope_factorization_total',n,p),readPower(p,add(e,1),x,contraX)))
export const helpers=[...prior,...[...entries].filter(([id])=>/^scope_factorization_(eq_exponent|dvd_exponent|pow_succ_false|pow_succ_imp_false|remainder_eq_zero)$/.test(id)).map(([id,r])=>[id,r.formula,r.script])]
