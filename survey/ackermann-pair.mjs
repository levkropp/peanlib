import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,posSucc,posPred} from '../tools/order.mjs'
import {power} from '../tools/graphs.mjs'
import {graph as G} from './ackermann-graph.mjs'
import './ackermann-advanced.mjs'
const [m,n,k,p,x,u,z,w,r]=vars('m n k p x u z w r')
const sq=x=>mul(x,x)
const read=(m,n,z,body)=>obtain(z,G(m,n,z),use('ack_total',m,n),body)
const strictR=(m,i,j,x,y,hi,hx,hy)=>ap(use('ack_right_strict',m,j,i,x,y),[lt(i,j),hi],[G(m,i,x),hx],[G(m,j,y),hy])
export const pairGraph=(n,k,x)=>and(imp(lt(n,k),eq(x,add(sq(k),n))),imp(le(k,n),eq(x,add(add(sq(n),n),k))))
const pairSmall=(n,k,p,x)=>trans(s(x),s(add(sq(k),n)),sq(s(p)),fromEq(s(x),s(add(sq(k),n)),congr(r,s(r),x,add(sq(k),n),mp(lt(n,k),left(imp(le(k,n),eq(x,add(add(sq(n),n),k))))))),
 trans(s(add(sq(k),n)),s(add(sq(p),p)),sq(s(p)),succLe(add(sq(k),n),add(sq(p),p),plus(sq(k),sq(p),n,p,times(k,p,k,p,undefined,undefined),'hyp')),witness(p,'ring')))
const pairBig=(n,k,p,x)=>trans(s(x),s(add(add(sq(n),n),k)),sq(s(p)),fromEq(s(x),s(add(add(sq(n),n),k)),congr(r,s(r),x,add(add(sq(n),n),k),mp(le(k,n),right(imp(lt(n,k),eq(x,add(sq(k),n)))),notLt(n,k)))),
 trans(s(add(add(sq(n),n),k)),s(add(add(sq(p),p),p)),sq(s(p)),succLe(add(add(sq(n),n),k),add(add(sq(p),p),p),plus(add(sq(n),n),add(sq(p),p),k,p,plus(sq(n),sq(p),n,p,times(n,p,n,p,undefined,undefined),'hyp'),'hyp')),fromEq(s(add(add(sq(p),p),p)),sq(s(p)))))
lemma('ack_pair_bound',[n,k,p,x],[le(n,p),le(k,p),pairGraph(n,k,x)],lt(x,sq(s(p))),cases(lt(x,sq(s(p))),lt(n,k),pairSmall(n,k,p,x),pairBig(n,k,p,x)))
lemma('ack_pair_growth',[m,n,k,p,x,u,z],[le(n,p),le(k,p),pairGraph(n,k,x),G(m,x,u),G(add(m,4),p,z)],lt(u,z),
 read(m,sq(s(p)),w,ltLe(u,w,z,strictR(m,x,sq(s(p)),u,w,apply('ack_pair_bound',[n,k,p,x])),
 weaken(w,z,apply('ack_square_composition',[m,p,w,z])))))
