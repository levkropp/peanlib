import './faulhaber-odd-vanish.mjs'
import {Uniform} from './faulhaber-uniform.mjs'
import {Swap} from './faulhaber-sign.mjs'
import {entries,vars,v,eq,lt,neg,imp,impl,and,conj,every,exists,gens,intros,pack,both,witnesses,via,sym,lemma,apply,use,obtain,obtainAll,cases} from '../tools/calculus.mjs'
import {even as E} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry} from '../tools/entry.mjs'
const [m,F,A,B,C,D,SA,SB,SC,SD,TA,TB,TC,TD,i,p,q,u,w,x,y]=vars('m F A B C D SA SB SC SD TA TB TC TD i p q u w x y')
const params=[A,B,C,D,SA,SB,SC,SD,TA,TB,TC,TD,m]
const swaps=[Swap(A,B,C,D,m,SA,SB),Swap(C,D,A,B,m,SC,SD),Swap(SA,SB,SC,SD,m,TA,TB),Swap(SC,SD,SA,SB,m,TC,TD)]
const p0=apply('faulhaber_odd_swap_entry_0',[A,B,C,D,m,SA,SB,i,u,p]),q0=apply('faulhaber_odd_swap_entry_0',[C,D,A,B,m,SC,SD,i,w,q])
const p1=apply('faulhaber_odd_swap_entry_1',[C,D,A,B,m,SC,SD,i,w,p]),q1=apply('faulhaber_odd_swap_entry_1',[A,B,C,D,m,SA,SB,i,u,q])
const x0=apply('faulhaber_odd_swap_entry_0',[SA,SB,SC,SD,m,TA,TB,i,x,u]),y0=apply('faulhaber_odd_swap_entry_0',[SC,SD,SA,SB,m,TC,TD,i,y,w])
const x1=apply('faulhaber_odd_swap_entry_1',[SA,SB,SC,SD,m,TA,TB,i,x,w]),y1=apply('faulhaber_odd_swap_entry_1',[SC,SD,SA,SB,m,TC,TD,i,y,u])
const ev=both(via(u,x0,p0),via(w,y0,q0))
const od=both(via(w,x1,p1),via(u,y1,q1))
export const DoubleSign=(A,B,C,D,TA,TB,TC,TD,m)=>{const [i,p,q,x,y]=vars('i p q x y');return every([i,p,q,x,y],impl(lt(i,m),entry(A,B,i,p),entry(C,D,i,q),entry(TA,TB,i,x),entry(TC,TD,i,y),and(eq(x,p),eq(y,q))))}
lemma('faulhaber_double_sign_cells',params,swaps,DoubleSign(A,B,C,D,TA,TB,TC,TD,m),gens([i,p,q,x,y],intros(5,obtain(u,entry(SA,SB,i,u),readEntry(SA,SB,i),obtain(w,entry(SC,SD,i,w),readEntry(SC,SD,i),cases(and(eq(x,p),eq(y,q)),E(i),ev,od))))))
const vs=[F,A,B,C,D,SA,SB,SC,SD,TA,TB,TC,TD]
const fields=[Uniform(m,F,A,B,C,D),...swaps,DoubleSign(A,B,C,D,TA,TB,TC,TD,m)]
let body=witnesses(vs,pack('hyp','hyp','hyp','hyp','hyp',apply('faulhaber_double_sign_cells',params)))
const args=[[SC,SD,SA,SB,TC,TD],[SA,SB,SC,SD,TA,TB],[C,D,A,B,SC,SD],[A,B,C,D,SA,SB]]
for(const [a,b,c,d,e,f] of args)body=obtainAll([e,f],Swap(a,b,c,d,m,e,f),apply('faulhaber_swap_total',[a,b,c,d,m]),body)
lemma('faulhaber_double_sign_total',[m],[],exists(vs,conj(...fields)),obtainAll([F,A,B,C,D],Uniform(m,F,A,B,C,D),apply('faulhaber_uniform_bundle_total',[m]),body))
const pf=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((t,h)=>imp(h,t),e.goal))}
lemma('faulhaber_complete_double_sign',[],[],and(pf('bernoulli_graph_bundle'),pf('faulhaber_double_sign_total')),both(use('bernoulli_graph_bundle'),use('faulhaber_double_sign_total')))
