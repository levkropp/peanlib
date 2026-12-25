import {helpers as prior} from './valuation-power-helpers.mjs'
import {valuation as V} from '../nat-valuation10/valuation-helpers-next.mjs'
import {v,vars,s,add,mul,eq,le,lt,neg,impl,every,gen,gens,intro,intros,mp,both,obtain,via,sym,lemma,apply,use,entries,invoke,cases,absurd,congr} from '../../tools/calculus.mjs'
import {refl,zero,fromEq,ne,change,weaken} from '../../tools/order.mjs'
import {power as P,quotient as Q,sub} from '../../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {pos,forward} from '../../tools/divisibility.mjs'
import {bound,nonzero} from '../../tools/prime.mjs'
import {onePower} from '../../tools/power.mjs'
const [p,a,b,x,q,e,f,z,r,j,l,k,u,w]=vars('qp qa qb qx qq qe qf qz qr qj ql qk qu qw')
const anz=mp(eq(a,0),'hyp',apply('dvd_zero_left',[a],[change(t=>dvd(t,a),b,0,'hyp','hyp')]))
const bnz=intro(anz)
const bpos=pos(b,bnz)
const zeroX=apply('quotient_zero',[b,x],[change(t=>Q(t,b,x),a,0,'hyp','hyp')])
const e0=invoke([j],[V(p,0,j)],eq(j,0),[e],[change(t=>V(p,t,e),a,0,'hyp','hyp')],use('scope_valuation_val_zero_right',p))
const q0=invoke([j],[V(p,0,j)],eq(j,0),[q],[change(t=>V(p,t,q),x,0,zeroX,'hyp')],use('scope_valuation_val_zero_right',p))
const z0=apply('sub_eq_zero',[e,f,z],['hyp',change(t=>le(t,f),0,e,sym(e0),zero(f))])
const zeroDivEq=via(0,q0,sym(z0))
const rGraph=apply('division_quotient',[a,b,r,0],[both(bpos,via(mul(b,r),'ring','hyp'))])
const qprod=via(mul(b,r),congr(j,mul(b,j),x,r,apply('quotient_unique',[a,b,x,r],['hyp',rGraph])),'hyp')
const xnz=intro(mp(eq(a,0),'hyp',via(mul(b,x),sym(qprod),mul(b,0),congr(j,mul(b,j),x,0),'ring')))
const eSum=invoke([j,l,w],[V(p,mul(b,x),j),V(p,b,l),V(p,x,w)],eq(j,add(l,w)),[e,f,q],[change(t=>V(p,t,e),a,mul(b,x),sym(qprod),'hyp'),'hyp','hyp'],apply('scope_valuation_val_mul_prime',[p,b,x],['hyp',bnz,xnz]))
const zEq=apply('add_sub_cancel_left',[f,q,z],[change(t=>sub(t,f,z),e,add(f,q),eSum,'hyp')])
const nonzeroDivEq=obtain(r,eq(mul(b,r),a),'hyp',sym(zEq))
lemma('scope_factorization_val_div_exact',[p,a,b],[Pr(p),dvd(b,a)],every([x,q,e,f,z],impl(Q(a,b,x),V(p,x,q),V(p,a,e),V(p,b,f),sub(e,f,z),eq(q,z))),gens([x,q,e,f,z],intros(5,cases(eq(q,z),eq(a,0),zeroDivEq,nonzeroDivEq))))
const general=(p,a,b,x,q,e,f,z,subProof='hyp',dvdProof='hyp')=>{const t=v('subout');return invoke([j,l,w,r,t],[Q(a,b,j),V(p,j,l),V(p,a,w),V(p,b,r),sub(w,r,t)],eq(l,t),[x,q,e,f,z],['hyp','hyp','hyp','hyp',subProof],apply('scope_factorization_val_div_exact',[p,a,b],['hyp',dvdProof]))}
const bpVal=invoke([j],[V(p,p,j)],eq(j,1),[f],['hyp'],apply('scope_valuation_val_base',[p],[bound(p)]))
const divPrime=obtain(f,V(p,p,f),use('scope_valuation_val_total',p,p),general(p,a,p,x,q,e,f,z,change(t=>sub(e,t,z),1,f,sym(bpVal),'hyp')))
lemma('scope_factorization_val_div_prime',[p,a],[Pr(p),dvd(p,a)],every([x,q,e,z],impl(Q(a,p,x),V(p,x,q),V(p,a,e),sub(e,1,z),eq(q,z))),gens([x,q,e,z],intros(4,divPrime)))
const powDv=(p,b,k)=>{const t=v('pwrDiv');return all(t,imp(P(p,k,t),dvd(t,b)))}
import {all,imp} from '../../tools/calculus.mjs'
const dPower=invoke([j],[P(p,k,j)],dvd(j,b),[a],['hyp'])
const basePowV=invoke([j,l],[P(p,k,j),V(p,j,l)],eq(l,k),[a,f],['hyp','hyp'],apply('scope_valuation_val_base_pow',[p,k],[bound(p)]))
const divPow=obtain(f,V(p,a,f),use('scope_valuation_val_total',p,a),general(p,b,a,x,q,e,f,z,change(t=>sub(e,t,z),k,f,sym(basePowV),'hyp'),dPower))
lemma('scope_factorization_val_div_pow',[p,k,b],[Pr(p),powDv(p,b,k)],every([a,x,q,e,z],impl(P(p,k,a),Q(b,a,x),V(p,x,q),V(p,b,e),sub(e,k,z),eq(q,z))),gens([a,x,q,e,z],intros(5,divPow)))
import {coprime as Cp} from '../../tools/graphs.mjs'
const notDvd=forward(Cp(p,b),neg(dvd(p,b)),apply('nat_prime_coprime_iff_not_dvd',[p,b]))
const valCoprime=invoke([j],[V(p,b,j)],eq(j,0),[f],['hyp'],apply('scope_valuation_val_of_not_dvd',[p,b],[notDvd]))
const divCoprime=obtain(f,V(p,b,f),use('scope_valuation_val_total',p,b),obtain(z,sub(e,f,z),use('sub_total',e,f),via(z,general(p,a,b,x,q,e,f,z),apply('sub_zero',[e,z],[change(t=>sub(e,t,z),f,0,valCoprime,'hyp')]))))
lemma('scope_factorization_val_div_coprime',[p,b,a],[Pr(p),Cp(p,b),dvd(b,a)],every([x,q,e],impl(Q(a,b,x),V(p,x,q),V(p,a,e),eq(q,e))),gens([x,q,e],intros(3,divCoprime)))
export const helpers=[...prior,...[...entries].filter(([id])=>/^scope_factorization_val_div/.test(id)).map(([id,r])=>[id,r.formula,r.script])]
