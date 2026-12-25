import {helpers as prior} from '../nat-bit14/bit-helpers.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel,prev} from '../../tools/order.mjs'
import {quotient as Q,remainder as R} from '../../tools/graphs.mjs'
import {remBound} from '../../tools/mod-order.mjs'
import {pos} from '../../tools/divisibility.mjs'
const [n,t,q,r]=vars('parN parT parQ parR')
const split=apply('quot_rem_identity',[n,2,q,r])
const qf=(d)=>apply('quotient_unique',[s(n),2,t,d],['hyp',apply('division_quotient',[s(n),2,d,d===q?1:0],[both(d===q?refl(2):posSucc(1),via(s(add(mul(2,q),r)),rw(r,d===q?0:1,'hyp'),congr(v,s(v),add(mul(2,q),r),n,split)))])])
const r1=eqLE(r,1,unsucc(r,1,remBound(n,2,r,posSucc(1),'hyp')),pos(r))
const target=eq(t,add(q,r))
const proof=cases(target,eq(r,0),via(q,qf(q),rw(r,0,'hyp')),have(eq(r,1),r1,via(s(q),qf(s(q)),rw(r,1,'hyp'))))
lemma('scope_bw_div2_succ',[n],[],every([t,q,r],impl(Q(s(n),2,t),Q(n,2,q),R(n,2,r),target)),gens([t,q,r],intros(3,proof)))
const [bb,xx]=vars('parB parX')
lemma('scope_bw_pair_unique',[n,bb,q,r,t],[eq(add(mul(2,q),bb),n),le(bb,1),R(n,2,r),Q(n,2,t)],and(eq(bb,r),eq(q,t)),both(apply('remainder_unique',[n,2,bb,r],[apply('division_remainder',[n,2,q,bb],[both(succLe(bb,1),'hyp')]),'hyp']),apply('quotient_unique',[n,2,q,t],[apply('division_quotient',[n,2,q,bb],[both(succLe(bb,1),'hyp')]),'hyp'])))
export const helpers=[...prior,...[...entries].filter(([id])=>id==='scope_bw_div2_succ'||id==='scope_bw_pair_unique').map(([id,r])=>[id,r.formula,r.script])]
