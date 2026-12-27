import './faulhaber-fixed-bernoulli.mjs'
import {FixedBern} from './faulhaber-fixed-bernoulli.mjs'
import {Uniform} from './faulhaber-uniform.mjs'
import {Swap} from './faulhaber-sign.mjs'
import {entries,vars,v,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,posSucc} from '../tools/order.mjs'
import {even as E} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry} from '../tools/entry.mjs'
import {forward} from '../tools/divisibility.mjs'
const [F,A,B,C,D,SA,SB,SC,SD,p,q,u,w]=vars('F A B C D SA SB SC SD p q u w')
const ps=vars('p0 p1 p2 p3 p4'),qs=vars('q0 q1 q2 q3 q4'),us=vars('u0 u1 u2'),ws=vars('w0 w1 w2')
const rel=(j,p,q)=>j===0?eq(p,add(q,F)):j===1?eq(mul(2,p),add(mul(2,q),F)):j===2?eq(mul(6,p),add(mul(6,q),F)):j===3?eq(p,q):eq(add(mul(30,p),F),mul(30,q))
const srel=(j,u,w)=>j===0?eq(u,add(w,F)):j===1?eq(add(mul(2,u),F),mul(2,w)):eq(mul(6,u),add(mul(6,w),F))
const swaps=[Swap(A,B,C,D,5,SA,SB),Swap(C,D,A,B,5,SC,SD)]
const oneParity=intro(mp(E(0),forward(E(add(0,1)),neg(E(0)),use('nat_even_add_one',0),change(t=>E(t),1,add(0,1),'ring','hyp')),witness(0,'ring')))
for(let i=0;i<3;i++){
 const par=i===1?neg(E(i)):E(i),parProof=i===1?oneParity:witness(i/2,'ring')
 const pp=i===1?q:p,qq=i===1?p:q,parity=i===1?1:0
 const readP=apply('faulhaber_odd_swap_entry_'+parity,[A,B,C,D,5,SA,SB,i,u,pp],[witness(4-i,'ring'),'hyp','hyp','hyp','hyp'])
 const readQ=apply('faulhaber_odd_swap_entry_'+parity,[C,D,A,B,5,SC,SD,i,w,qq],[witness(4-i,'ring'),'hyp','hyp','hyp','hyp'])
 lemma('faulhaber_fixed_signed_cell_'+i,[F,A,B,C,D,SA,SB,SC,SD,p,q,u,w],[...swaps,entry(A,B,i,p),entry(C,D,i,q),entry(SA,SB,i,u),entry(SC,SD,i,w),rel(i,p,q)],srel(i,u,w),have(par,parProof,rw(u,pp,readP,rw(w,qq,readQ,i===1?sym('hyp'):'hyp'))))
}
const prev=[Uniform(5,F,A,B,C,D),...ps.map((p,j)=>entry(A,B,j,p)),...qs.map((q,j)=>entry(C,D,j,q)),...ps.map((p,j)=>rel(j,p,qs[j]))]
const vf=[F,A,B,C,D,SA,SB,SC,SD,...us,...ws]
const fields=[Uniform(5,F,A,B,C,D),...swaps,...us.map((u,i)=>entry(SA,SB,i,u)),...ws.map((w,i)=>entry(SC,SD,i,w)),...us.map((u,i)=>srel(i,u,ws[i]))]
export const FixedSigned=exists(vf,conj(...fields))
let body=witnesses(vf,pack(...fields.map(()=> 'hyp')))
for(let i=2;i>=0;i--)body=have(srel(i,us[i],ws[i]),apply('faulhaber_fixed_signed_cell_'+i,[F,A,B,C,D,SA,SB,SC,SD,ps[i],qs[i],us[i],ws[i]]),body)
for(let i=2;i>=0;i--){body=obtain(ws[i],entry(SC,SD,i,ws[i]),readEntry(SC,SD,i),body);body=obtain(us[i],entry(SA,SB,i,us[i]),readEntry(SA,SB,i),body)}
body=obtainAll([SA,SB],swaps[0],apply('faulhaber_swap_total',[A,B,C,D,5]),obtainAll([SC,SD],swaps[1],apply('faulhaber_swap_total',[C,D,A,B,5]),body))
lemma('faulhaber_fixed_signed_bernoulli',[],[],FixedSigned,obtainAll([F,A,B,C,D,...ps,...qs],conj(...prev),use('faulhaber_fixed_bernoulli'),unpack(prev,'hyp',body)))
const pf=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((t,h)=>imp(h,t),e.goal))}
lemma('faulhaber_complete_fixed_bernoulli_both',[],[],and(pf('bernoulli_graph_bundle'),and(FixedBern,FixedSigned)),both(use('bernoulli_graph_bundle'),both(use('faulhaber_fixed_bernoulli'),use('faulhaber_fixed_signed_bernoulli'))))
