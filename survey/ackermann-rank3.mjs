import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,change} from '../tools/order.mjs'
import {power} from '../tools/graphs.mjs'
import {graph} from './ackermann-graph.mjs'
import './ackermann-bounds.mjs'
import '../tools/recursion.mjs'
const [n,z,p,q,t,k,x,y]=vars('n z p q t k x y')
const G=graph
const P=n=>every([z,p],impl(G(3,n,z),power(2,add(n,3),p),eq(add(z,3),p)))
const powStep=(n,x,pr)=>apply('power_step',[2,n,x],[pr])
const pow1=change(z=>power(2,1,z),mul(1,2),2,'ring',powStep(0,1,use('power_start',2)))
const pow2=change(z=>power(2,2,z),mul(2,2),4,'ring',powStep(1,2,pow1))
const pow3=change(z=>power(2,3,z),mul(4,2),8,'ring',powStep(2,4,pow2))
const powBase=ap(use('power_unique',2,3,p,8),[power(2,3,p),change(t=>power(2,t,p),add(0,3),3,'ring','hyp')],[power(2,3,8),pow3])
const ack5=mp(G(2,1,z),use('ack_two',1,z),apply('ack_at_succ_zero',[2,z]))
const base=gens([z,p],intros(2,via(add(add(mul(2,1),3),3),congr(t,add(t,3),z,add(mul(2,1),3),ack5),8,'ring',sym(powBase))))
const inv=(n,z,t,body)=>obtain(t,and(G(3,n,t),G(2,t,z)),apply('ack_at_succ_succ',[2,n,z]),unpack([G(3,n,t),G(2,t,z)],'hyp',body))
const step=gens([z,p],intros(2,inv(n,z,t,obtain(q,power(2,add(n,3),q),use('power_total',2,add(n,3)),
 have(eq(add(t,3),q),invoke([x,y],[G(3,n,x),power(2,add(n,3),y)],eq(add(x,3),y),[t,q]),
 have(eq(z,add(mul(2,t),3)),mp(G(2,t,z),use('ack_two',t,z)),
 have(eq(p,mul(q,2)),apply('power_at_succ',[2,add(n,3),q,p],[undefined,change(k=>power(2,k,p),add(s(n),3),s(add(n,3)),'ring','hyp')]),
 via(add(add(mul(2,t),3),3),congr(k,add(k,3),z,add(mul(2,t),3)),mul(add(t,3),2),'ring',mul(q,2),congr(k,mul(k,2),add(t,3),q),sym()))))))))
lemma('ack_rank_three',[],[],all(n,P(n)),induct(n,base,step))
