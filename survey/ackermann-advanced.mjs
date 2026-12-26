import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,posSucc,posPred} from '../tools/order.mjs'
import {power} from '../tools/graphs.mjs'
import {graph as G} from './ackermann-graph.mjs'
import './ackermann-rank3.mjs'
const [m,n,p,k,i,j,x,y,z,t,u,w,a,b,d,q,r]=vars('m n p k i j x y z t u w a b d q r')
const sq=x=>mul(x,x)
const same=(m,n,x,y,p,q)=>ap(use('ack_unique',m,n,x,y),[G(m,n,x),p],[G(m,n,y),q])
const lo=(m,n,z,pr)=>mp(G(m,n,z),use('ack_lower',m,n,z),pr)
const strictR=(m,i,j,x,y,hi,hx,hy)=>ap(use('ack_right_strict',m,j,i,x,y),[lt(i,j),hi],[G(m,i,x),hx],[G(m,j,y),hy])
const strictL=(n,i,j,x,y,hi,hx,hy)=>ap(use('ack_left_strict',n,j,i,x,y),[lt(i,j),hi],[G(i,n,x),hx],[G(j,n,y),hy])
const read=(m,n,z,body)=>obtain(z,G(m,n,z),use('ack_total',m,n),body)
const inv0=(n,z,pr)=>apply('ack_at_zero',[n,z],[pr])
const invSZ=(m,z,pr)=>apply('ack_at_succ_zero',[m,z],[pr])
const invSS=(m,n,z,t,pr,body)=>obtain(t,and(G(s(m),n,t),G(m,t,z)),apply('ack_at_succ_succ',[m,n,z],[pr]),unpack([G(s(m),n,t),G(m,t,z)],'hyp',body))
const stepSS=(m,n,t,z,h1,h2)=>apply('ack_step_succ',[m,n,t,z],[h1,h2])
lemma('ack_right_le',[m,i,j,x,y],[le(i,j),G(m,i,x),G(m,j,y)],le(x,y),cases(le(x,y),eq(i,j),
 fromEq(x,y,same(m,j,x,y,change(t=>G(m,t,x),i,j,'hyp','hyp'))),weaken(x,y,strictR(m,i,j,x,y,strict(i,j)))))
lemma('ack_left_le',[n,i,j,x,y],[le(i,j),G(i,n,x),G(j,n,y)],le(x,y),cases(le(x,y),eq(i,j),
 fromEq(x,y,same(j,n,x,y,change(t=>G(t,n,x),i,j,'hyp','hyp'))),weaken(x,y,strictL(n,i,j,x,y,strict(i,j)))))
const rle=(m,i,j,x,y,h,p,q)=>apply('ack_right_le',[m,i,j,x,y],[h,p,q])
const lle=(n,i,j,x,y,h,p,q)=>apply('ack_left_le',[n,i,j,x,y],[h,p,q])
const shiftProp=n=>every([x,y],impl(G(m,s(n),x),G(s(m),n,y),le(x,y)))
const shiftBase=gens([x,y],intros(2,fromEq(x,y,same(m,1,x,y,'hyp',invSZ(m,y)))))
const shiftStep=gens([x,y],intros(2,invSS(m,n,y,t,'hyp',rle(m,s(s(n)),t,x,y,trans(s(s(n)),s(add(s(m),n)),t,witness(m,'ring'),lo(s(m),n,t)),undefined,undefined))))
lemma('ack_shift_compare',[m],[],all(n,shiftProp(n)),induct(n,shiftBase,shiftStep))
const shift=(m,n,x,y,h1,h2)=>ap(use('ack_shift_compare',m,n,x,y),[G(m,s(n),x),h1],[G(s(m),n,y),h2])
const compGoal=lt(x,z)
const comp=read(p,t,u,read(s(p),k,w,read(p,w,y,
 have(le(x,u),lle(t,m,p,x,u),have(lt(t,w),strictL(k,n,s(p),t,w,leLt(n,p,s(p),'hyp',refl(s(p)))),
 have(lt(u,y),strictR(p,t,w,u,y),have(G(s(p),s(k),y),stepSS(p,k,w,y),
 leLt(x,u,z,'hyp',ltLe(u,y,z,'hyp',shift(s(p),k,y,z,'hyp',change(j=>G(j,k,z),add(p,2),s(s(p)),'ring','hyp')))))))))))
lemma('ack_composition_bound',[m,n,p,k,t,x,z],[le(m,p),le(n,p),G(n,k,t),G(m,t,x),G(add(p,2),k,z)],compGoal,comp)
// The initial rank 0 case uses (n+2)^2+3 <= 2^(n+3), proven by induction.
const smallPow=(A,n,z,pr)=>apply('power_step',[A,n,z],[pr])
const pow1=change(z=>power(2,1,z),mul(1,2),2,'ring',smallPow(2,0,1,use('power_start',2)))
const pow2=change(z=>power(2,2,z),mul(2,2),4,'ring',smallPow(2,1,2,pow1))
const pow3=change(z=>power(2,3,z),mul(4,2),8,'ring',smallPow(2,2,4,pow2))
const powEq0=p=>ap(use('power_unique',2,3,p,8),[power(2,3,p),change(t=>power(2,t,p),add(0,3),3,'ring','hyp')],[power(2,3,8),pow3])
const poly=n=>add(sq(add(n,2)),3)
const polyP=n=>all(p,imp(power(2,add(n,3),p),le(poly(n),p)))
const polyBase=gen(p,intro(change(t=>le(poly(0),t),8,p,sym(powEq0(p)),witness(1,'ring'))))
const polyStep=gen(p,intro(obtain(q,power(2,add(n,3),q),use('power_total',2,add(n,3)),change(t=>le(poly(s(n)),t),mul(q,2),p,sym(apply('power_at_succ',[2,add(n,3),q,p],[undefined,change(k=>power(2,k,p),add(s(n),3),s(add(n,3)),'ring','hyp')])),
 trans(poly(s(n)),mul(poly(n),2),mul(q,2),witness(add(add(mul(n,n),mul(2,n)),2),'ring'),times(poly(n),q,2,2,mp(power(2,add(n,3),q),spec(r,imp(power(2,add(n,3),r),le(poly(n),r)),q)),refl(2)))))))
lemma('ack_power_square',[],[],all(n,polyP(n)),induct(n,polyBase,polyStep))
const sqBound=(m,n)=>every([x,y],impl(G(m,n,x),G(add(m,3),n,y),le(sq(s(x)),y)))
const sqRow=m=>{const n=v('n');return all(n,sqBound(m,n))}
const sqBase=gen(n,gens([x,y],intros(2,
 obtain(p,power(2,add(n,3),p),use('power_total',2,add(n,3)),
 have(eq(add(y,3),p),ap(use('ack_rank_three',n,y,p),[G(3,n,y),change(t=>G(t,n,y),add(0,3),3,'ring','hyp')],[power(2,add(n,3),p),'hyp']),
 change(t=>le(sq(s(t)),y),s(n),x,sym(inv0(n,x)),change(q=>le(q,y),sq(add(n,2)),sq(s(s(n))),'ring',cancel(sq(add(n,2)),y,3,
 change(t=>le(poly(n),t),p,add(y,3),sym(),mp(power(2,add(n,3),p),use('ack_power_square',n,p)))))))))))
const sqZero=gens([x,y],intros(2,invoke([i,a,b],[G(m,i,a),G(add(m,3),i,b)],le(sq(s(a)),b),[1,x,y],
 [invSZ(m,x),invSZ(add(m,3),y,change(t=>G(t,0,y),add(s(m),3),s(add(m,3)),'ring','hyp'))])))
const sqSucc=gens([x,y],intros(2,
 invSS(m,n,x,u,'hyp',invSS(add(m,3),n,y,w,change(t=>G(t,s(n),y),add(s(m),3),s(add(m,3)),'ring','hyp'),
 read(add(m,3),u,t,trans(sq(s(x)),t,y,
 invoke([i,a,b],[G(m,i,a),G(add(m,3),i,b)],le(sq(s(a)),b),[u,x,t]),
 rle(add(m,3),u,w,t,y,lle(n,s(m),s(add(m,3)),u,w,witness(3,'ring')))))))))
lemma('ack_square_bound',[],[],all(m,sqRow(m)),induct(m,sqBase,induct(n,sqZero,sqSucc)))
const sqBoundUse=(m,n,x,y,h1,h2)=>ap(use('ack_square_bound',m,n,x,y),[G(m,n,x),h1],[G(add(m,3),n,y),h2])
const succLt=(a,b,p)=>change(q=>lt(s(a),q),add(b,1),s(b),'ring',change(q=>lt(q,add(b,1)),add(a,1),s(a),'ring',plusLt(a,b,1,1,p,refl(1))))
const sqStrict=(a,b,p)=>timesLt(s(a),s(b),s(a),s(b),succLt(a,b,p),posSucc(a),weaken(s(a),s(b),succLt(a,b,p)))
// Composition with a square argument grows below rank m+4.
const sqComp=read(m,n,a,read(m,sq(s(a)),b,read(add(m,3),n,d,read(m,d,t,read(add(m,2),d,w,
 have(lt(n,a),leLt(n,add(m,n),a,witness(m,'ring'),lo(m,n,a)),
 have(lt(sq(s(n)),sq(s(a))),sqStrict(n,a,'hyp'),
 have(lt(x,b),strictR(m,sq(s(n)),sq(s(a)),x,b),have(le(sq(s(a)),d),sqBoundUse(m,n,a,d),have(le(b,t),rle(m,sq(s(a)),d,b,t),have(le(t,w),lle(d,m,add(m,2),t,w,witness(2,'rfl')),
 have(G(add(m,3),s(n),w),change(k=>G(k,s(n),w),s(add(m,2)),add(m,3),'ring',stepSS(add(m,2),n,d,w,change(k=>G(k,n,d),add(m,3),s(add(m,2)),'ring','hyp'),'hyp')),
 ltLe(x,b,z,'hyp',trans(b,t,z,'hyp',trans(t,w,z,'hyp',shift(add(m,3),n,w,z,'hyp',change(k=>G(k,n,z),add(m,4),s(add(m,3)),'ring','hyp')))))))))))))))))
lemma('ack_square_composition',[m,n,x,z],[G(m,sq(s(n)),x),G(add(m,4),n,z)],lt(x,z),sqComp)

