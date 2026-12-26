import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,entries,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,posSucc,posPred} from '../tools/order.mjs'
import {graph,total,uniqueAt,uniqueRow} from './ackermann-graph.mjs'
const [m,n,p,k,z,x,y,u,w,t,i,j]=vars('m n p k z x y u w t i j')
const g=graph
const inv0=(n,z,pr)=>apply('ack_at_zero',[n,z],[pr])
const invSZ=(m,z,pr)=>apply('ack_at_succ_zero',[m,z],[pr])
const invSS=(m,n,z,t,pr,body)=>obtain(t,and(g(s(m),n,t),g(m,t,z)),apply('ack_at_succ_succ',[m,n,z],[pr]),unpack([g(s(m),n,t),g(m,t,z)],'hyp',body))
const tot=(m,n,z,body)=>{const q=v('q');return obtain(z,g(m,n,z),spec(q,total(q),m,use('ack_total')),body)} // specialized below
const read=(m,n,z,body)=>obtain(z,g(m,n,z),use('ack_total',m,n),body)
const same=(m,n,x,y,p,q)=>ap(use('ack_unique',m,n,x,y),[g(m,n,x),p],[g(m,n,y),q])
const lowerAt=(m,n)=>{const z=v('z');return all(z,imp(g(m,n,z),lt(add(m,n),z)))}
const lowerRow=m=>{const n=v('n');return all(n,lowerAt(m,n))}
const lowerOne=(m,n,z,pr)=>{const q=v('z');return invoke([q],[g(m,n,q)],lt(add(m,n),q),[z],[pr])}
const lowerOuter=(m,n,z,pr)=>{const q=v('n');return lowerOne(m,n,z,pr===undefined?'hyp':pr)}
const lowerRowUse=(m,n,z,pr)=>{const i=v('i'),q=v('z');return invoke([i,q],[g(m,i,q)],lt(add(m,i),q),[n,z],[pr])}
const base=gen(n,gen(z,intro(change(t=>lt(add(0,n),t),s(n),z,sym(inv0(n,z)),fromEq(s(add(0,n)),s(n))))))
const sz=gen(z,intro(change(q=>lt(q,z),add(m,1),add(s(m),0),'ring',lowerRowUse(m,1,z,invSZ(m,z)))))
const ss=gen(z,intro(invSS(m,n,z,t,'hyp',leLt(add(s(m),s(n)),add(m,t),z,
 trans(add(s(m),s(n)),t,add(m,t),trans(add(s(m),s(n)),s(add(s(m),n)),t,fromEq(add(s(m),s(n)),s(add(s(m),n))),lowerOne(s(m),n,t)),witness(m,'ring')),lowerRowUse(m,t,z)))))
lemma('ack_lower',[],[],all(m,lowerRow(m)),induct(m,base,induct(n,sz,ss)))
const lo=(m,n,z,pr)=>mp(g(m,n,z),use('ack_lower',m,n,z),pr)
const rightStep=m=>every([n,x,y],impl(g(m,n,x),g(m,s(n),y),lt(x,y)))
const rightBase=gens([n,x,y],intros(2,change(q=>lt(x,q),s(s(n)),y,sym(inv0(s(n),y)),change(q=>lt(q,s(s(n))),s(n),x,sym(inv0(n,x)),refl(s(s(n)))))))
const rightSucc=gens([n,x,y],intros(2,invSS(m,n,y,t,'hyp',
 change(q=>lt(q,y),t,x,same(s(m),n,t,x),leLt(t,add(m,t),y,witness(m,'ring'),lo(m,t,y,'hyp'))))))
lemma('ack_right_step',[],[],all(m,rightStep(m)),induct(m,rightBase,rightSucc))
const rs=(m,n,x,y,p,q)=>ap(use('ack_right_step',m,n,x,y),[g(m,n,x),p],[g(m,s(n),y),q])
const rightStrict=(m,j)=>every([i,x,y],impl(lt(i,j),g(m,i,x),g(m,j,y),lt(x,y)))
const strict0=gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i)))))
const eqLast=change(q=>lt(x,y),i,j,'hyp',rs(m,j,x,y,change(q=>g(m,q,x),i,j,'hyp','hyp'),'hyp'))
const lessLast=have(lt(i,j),strict(i,j,unsucc(i,j)),
 read(m,j,t,ltLe(x,t,y,invoke([p,k,u],[lt(p,j),g(m,p,k),g(m,j,u)],lt(k,u),[i,x,t]),weaken(t,y,rs(m,j,t,y,'hyp','hyp')))))
const strictS=gens([i,x,y],intros(3,cases(lt(x,y),eq(i,j),eqLast,lessLast)))
lemma('ack_right_strict',[m],[],all(j,rightStrict(m,j)),induct(j,strict0,strictS))
const rstrict=(m,i,j,x,y,h,p,q)=>ap(use('ack_right_strict',m,j,i,x,y),[lt(i,j),h],[g(m,i,x),p],[g(m,j,y),q])
const leftStep=(m,n)=>every([x,y],impl(g(m,n,x),g(s(m),n,y),lt(x,y)))
const leftRow=m=>{const n=v('n');return all(n,leftStep(m,n))}
const leftBase=gen(n,gens([x,y],intros(2,change(q=>lt(q,y),s(n),x,sym(inv0(n,x)),change(q=>lt(q,y),add(1,n),s(n),'ring',lo(1,n,y))))))
const leftZero=gens([x,y],intros(2,invoke([i,p,k],[g(m,i,p),g(s(m),i,k)],lt(p,k),[1,x,y],[invSZ(m,x),invSZ(s(m),y)])))
const leftSS=gens([x,y],intros(2,invSS(m,n,x,u,'hyp',invSS(s(m),n,y,w,'hyp',
 read(s(m),u,t,
 have(lt(x,t),invoke([i,j,p],[g(m,i,j),g(s(m),i,p)],lt(j,p),[u,x,t]), // replaced with explicit below
 have(lt(u,w),invoke([p,k],[g(s(m),n,p),g(s(s(m)),n,k)],lt(p,k),[u,w]),
 ltLe(x,t,y,'hyp',weaken(t,y,rstrict(s(m),u,w,t,y,'hyp','hyp','hyp'))))))))))
lemma('ack_left_step',[],[],all(m,leftRow(m)),induct(m,leftBase,induct(n,leftZero,leftSS)))
const ls=(m,n,x,y,p,q)=>ap(use('ack_left_step',m,n,x,y),[g(m,n,x),p],[g(s(m),n,y),q])
const leftStrict=(n,j)=>every([i,x,y],impl(lt(i,j),g(i,n,x),g(j,n,y),lt(x,y)))
const leqLast=ls(j,n,x,y,change(q=>g(q,n,x),i,j,'hyp','hyp'),'hyp')
const llessLast=have(lt(i,j),strict(i,j,unsucc(i,j)),read(j,n,t,ltLe(x,t,y,
 invoke([p,k,u],[lt(p,j),g(p,n,k),g(j,n,u)],lt(k,u),[i,x,t]),weaken(t,y,ls(j,n,t,y,'hyp','hyp')))))
lemma('ack_left_strict',[n],[],all(j,leftStrict(n,j)),induct(j,strict0,gens([i,x,y],intros(3,cases(lt(x,y),eq(i,j),leqLast,llessLast)))))
const oneN=n=>all(z,imp(g(1,n,z),eq(z,add(n,2))))
const twoN=n=>all(z,imp(g(2,n,z),eq(z,add(mul(2,n),3))))
const oneBase=gen(z,intro(via(2,inv0(1,z,invSZ(0,z)),'ring')))
const oneStep=gen(z,intro(invSS(0,n,z,t,'hyp',via(s(t),inv0(t,z),via(s(add(n,2)),congr(k,s(k),t,add(n,2),mp(g(1,n,t),spec(p,imp(g(1,n,p),eq(p,add(n,2))),t))),'ring')))))
lemma('ack_one',[],[],all(n,oneN(n)),induct(n,oneBase,oneStep))
const one=(n,z,pr)=>mp(g(1,n,z),use('ack_one',n,z),pr)
const twoBase=gen(z,intro(via(add(1,2),one(1,z,invSZ(1,z)),'ring')))
const twoStep=gen(z,intro(invSS(1,n,z,t,'hyp',via(add(t,2),one(t,z),via(add(add(mul(2,n),3),2),congr(k,add(k,2),t,add(mul(2,n),3),mp(g(2,n,t),spec(p,imp(g(2,n,p),eq(p,add(mul(2,n),3))),t))),'ring')))))
lemma('ack_two',[],[],all(n,twoN(n)),induct(n,twoBase,twoStep))
