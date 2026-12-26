// Lattice path proof: floor rectangles, no diagonal point for coprime prime denominator.
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {quotient as Q} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {pos,dvdLE,forward,reverse,iff,addRightCan} from '../../tools/divisibility.mjs'
import {primeNz,primeSplit} from '../../tools/prime.mjs'
import {lowerQ,upperQ,toMul,toQuot} from '../../tools/division.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_FLOOR_LIB='1'
const {trace,parts,once,readTrace,stepAt,finish,formula}=await import('../euclid-euler/sigma-traces.mjs')
const {F,step}=await import('./floor-sum.mjs')
const [p,q,i,j,l,m,x,y,z,a,b,c,d,h,t,k,u,v,w,A,B,I,J,X,Y,T,U,V]=vars('p q i j len1 len2 x y z a b c d h t k u v w A B I J X Y T U V')
const eqQ=(n,p,k,z)=>apply('scope_qr_quotient_between',[n,p,k,z])
const pre=[lt(0,p),Q(x,p,z),le(mul(p,k),x),lt(x,mul(p,s(k)))]
const le1=toQuot(x,p,z,k)
const le2=notLt(k,z,intro(conflict(x,mul(p,s(k)),'hyp',trans(mul(p,s(k)),mul(p,z),x,times(p,p,s(k),z,refl(p),'hyp'),lowerQ(x,p,z)))))
lemma('scope_qr_quotient_between',[x,p,k,z],pre,eq(k,z),eqLE(k,z,le1,le2))
const leftR=step(p,q),rightR=step(q,p)
const R=(i,j,x,y)=>eq(add(x,y),mul(i,j))
const check=(i,j)=>[lt(mul(i,q),mul(p,s(j))),lt(mul(j,p),mul(q,s(i)))]
const noCross=[Pr(p),neg(dvd(p,q)),lt(i,p),neg(eq(add(i,j),0))]
const pdi=primeSplit(p,q,i,'hyp',change(t=>dvd(p,t),mul(i,q),mul(q,i),'ring',witness(j,via(mul(j,p),'ring',sym()))))
const iZero=cases(eq(i,0),eq(i,0),'hyp',absurd(conflict(i,p,'hyp',dvdLE(p,i,pdi,'hyp'))))
const jZero=cases(eq(j,0),eq(j,0),'hyp',absurd(conflict(0,mul(j,p),posMul(j,p,pos(j),apply('nat_prime_pos',[p])),fromEq(mul(j,p),0,via(mul(i,q),sym(),rw(i,0,'hyp','ring'))))))
lemma('scope_qr_no_cross',[p,q,i,j],noCross,neg(eq(mul(i,q),mul(j,p))),
 intro(have(eq(i,0),iZero,have(eq(j,0),jZero,mp(eq(add(i,j),0),'hyp',rw(i,0,'hyp',rw(j,0,'hyp','ring')))))))
// A left move on the lattice path, from (i,j) to (i+1,j). The crossing
// bounds ensure floor((i+1)*q/p)=j. This uses the full PA quotient graph,
// not a host-level division result.
const earlier=all(t,imp(E(a,b,i,t),R(i,j,t,y)))
const reduct=[lt(0,p),le(s(i),l),once(leftR,a,b,l),E(a,b,s(i),x),lt(mul(j,p),mul(s(i),q)),check(s(i),j)[0],earlier]
const old=spec(t,imp(E(a,b,i,t),R(i,j,t,y)),z)
const oldEq=mp(E(a,b,i,z),old)
const qEq=eqQ(mul(s(i),q),p,j,k)
const stepProof=stepAt(leftR,a,b,l,i,z,x)
const newEq=via(add(add(z,k),y),congr(t,add(t,y),x,add(z,k)),add(add(z,j),y),congr(t,add(add(z,t),y),k,j,sym(qEq)),add(add(z,y),j),'ring',add(mul(i,j),j),congr(t,add(t,j),add(z,y),mul(i,j),oldEq),'ring')
lemma('scope_qr_lattice_left',[p,q,l,a,b,i,j,x,y],reduct,R(s(i),j,x,y),
 have(le(mul(p,j),mul(s(i),q)),weaken(mul(p,j),mul(s(i),q),change(t=>lt(t,mul(s(i),q)),mul(j,p),mul(p,j),'ring','hyp')),
 obtain(z,E(a,b,i,z),readEntry(a,b,i),obtain(k,and(Q(mul(s(i),q),p,k),eq(x,add(z,k))),stepProof,unpack([Q(mul(s(i),q),p,k),eq(x,add(z,k))],'hyp',
 have(lt(mul(s(i),q),mul(p,s(j))),'hyp',newEq))))))
// The rectangle theorem works at arbitrary bounds L,M and complete traces.
// Assume prime p, p∤q, L<p, q>0. The full theorem specializes to L=p/2,
// M=q/2 in a later arithmetic lemma.
const hs=[Pr(p),lt(0,q),neg(dvd(p,q)),lt(l,p),E(a,b,0,0),E(c,d,0,0),once(leftR,a,b,l),once(rightR,c,d,m)]
const at=(i,j,x,y,K)=>[eq(add(i,j),K),le(i,l),le(j,m),E(a,b,i,x),E(c,d,j,y),...check(i,j)]
const prop=K=>every([I,J,X,Y],impl(...at(I,J,X,Y,K),R(I,J,X,Y)))
const zeroEq=i=>eq(i,0)
const initial=gens([I,J,X,Y],intros(7,
 have(eq(I,0),eqLE(I,0,change(t=>le(I,t),add(I,J),0,'hyp',witness(J,'ring')),zero(I)),
 have(eq(J,0),eqLE(J,0,change(t=>le(J,t),add(I,J),0,'hyp',witness(I,'ring')),zero(J)),
 have(eq(X,0),sameEntry(a,b,0,X,0,change(t=>E(a,b,t,X),I,0,'hyp','hyp'),'hyp'),
 have(eq(Y,0),sameEntry(c,d,0,Y,0,change(t=>E(c,d,t,Y),J,0,'hyp','hyp'),'hyp'),
 rw(I,0,'hyp',rw(J,0,'hyp',rw(X,0,'hyp',rw(Y,0,'hyp','ring'))))))))))
// For strict i*q>j*p, i>0. Extract predecessor, then use previous
// shell's equality and proven left-move lemma.
const axisPos=(i,j,p,q,proof='hyp')=>strict(0,i,zero(i),intro(conflict(mul(j,p),0,change(t=>lt(mul(j,p),t),mul(i,q),0,rw(i,0,sym(),'ring'),proof),zero(mul(j,p)))))
const leftPrev=()=>{
 const [v,x0]=vars('preLeft priorSum')
 const iEq=eq(I,s(v))
 const sumK=addRightCan(add(v,J),k,1,via(add(I,J),rw(I,s(v) ,'hyp','ring'),s(k),'hyp','ring'))
 const vLe=trans(v,s(v),l,use('le_succ',v),change(t=>le(t,l),I,s(v),'hyp','hyp'))
 const vLeI=change(t=>le(v,t),s(v),I,sym(),use('le_succ',v))
 const oldTop=leLt(mul(v,q),mul(I,q),mul(p,s(J)),times(v,I,q,q,vLeI,refl(q)),'hyp')
 const oldBottom=change(t=>lt(mul(J,p),mul(q,t)),I,s(v) ,'hyp',change(t=>lt(mul(J,p),t),mul(I,q),mul(q,I),'ring','hyp'))
 const [i1,j1,x1,y1]=vars('ihI ihJ ihX ihY')
 const ih=invoke([i1,j1,x1,y1],at(i1,j1,x1,y1,k),R(i1,j1,x1,y1),[v,J,x0,Y],[sumK,vLe,'hyp','hyp','hyp',oldTop,oldBottom])
 const prevAll=gen(x0,intro(ih))
 return obtain(v,iEq,posPred(I,axisPos(I,J,p,q)),
 change(t=>R(t,J,X,Y),s(v),I,sym(),apply('scope_qr_lattice_left',[p,q,l,a,b,v,J,X,Y],[apply('nat_prime_pos',[p]),change(t=>le(t,l),I,s(v) ,'hyp','hyp'),'hyp',change(t=>E(a,b,t,X),I,s(v) ,'hyp','hyp'),change(t=>lt(mul(J,p),mul(t,q)),I,s(v) ,'hyp','hyp'),change(t=>lt(mul(t,q),mul(p,s(J))),I,s(v) ,'hyp','hyp'),prevAll])))
}
const rightPrev=()=>{
 const [v,y0]=vars('preRight priorSum')
 const jEq=eq(J,s(v))
 const sumK=addRightCan(add(I,v),k,1,via(add(I,J),rw(J,s(v) ,'hyp','ring'),s(k),'hyp','ring'))
 const vLe=trans(v,s(v),m,use('le_succ',v),change(t=>le(t,m),J,s(v) ,'hyp','hyp'))
 const vLeJ=change(t=>le(v,t),s(v),J,sym(),use('le_succ',v))
 const oldBottom=leLt(mul(v,p),mul(J,p),mul(q,s(I)),times(v,J,p,p,vLeJ,refl(p)),'hyp')
 const oldTop=change(t=>lt(mul(I,q),mul(p,t)),J,s(v) ,'hyp',change(t=>lt(mul(I,q),t),mul(J,p),mul(p,J),'ring','hyp'))
 const [i1,j1,x1,y1]=vars('ihI ihJ ihX ihY')
 const ih=invoke([i1,j1,x1,y1],at(i1,j1,x1,y1,k),R(i1,j1,x1,y1),[I,v,X,y0],[sumK,'hyp',vLe,'hyp','hyp',oldTop,oldBottom])
 const prevAll=gen(y0,intro(via(add(X,y0),'ring',mul(I,v),ih,'ring')))
 const result=apply('scope_qr_lattice_left',[q,p,m,c,d,v,I,Y,X],['hyp',change(t=>le(t,m),J,s(v) ,'hyp','hyp'),'hyp',change(t=>E(c,d,t,Y),J,s(v) ,'hyp','hyp'),change(t=>lt(mul(I,q),mul(t,p)),J,s(v) ,'hyp','hyp'),change(t=>lt(mul(t,p),mul(q,s(I))),J,s(v) ,'hyp','hyp'),prevAll])
 return obtain(v,jEq,posPred(J,axisPos(J,I,q,p)),
 via(add(Y,X),'ring',mul(s(v),I),result,rw(J,s(v) ,'hyp','ring')))
}
const Ibound=leLt(I,l,p,'hyp','hyp')
const nzSum=intro(mp(eq(0,s(k)),ne(0,s(k),posSucc(k)),via(add(I,J),sym(),'hyp')))
const crossNE=apply('scope_qr_no_cross',[p,q,I,J],['hyp','hyp',Ibound,nzSum])
const goal=R(I,J,X,Y)
const crossRight=lt(mul(I,q),mul(J,p))
const shell=gens([I,J,X,Y],intros(7,have(neg(eq(mul(I,q),mul(J,p))),crossNE,
 cases(goal,lt(mul(J,p),mul(I,q)),leftPrev(),have(crossRight,strict(mul(I,q),mul(J,p),notLt(mul(J,p),mul(I,q),'hyp'),'hyp'),rightPrev())))))
const complete=induct(k,initial,shell)
const finalProof=invoke([I,J,X,Y],at(I,J,X,Y,add(l,m)),R(I,J,X,Y),[l,m,x,y],['rfl',refl(l),refl(m),'hyp','hyp','hyp','hyp'],spec(k,prop(k),add(l,m),complete))
lemma('scope_qr_lattice_rectangle',[p,q,l,m,a,b,c,d,x,y],[...hs,E(a,b,l,x),E(c,d,m,y),...check(l,m)],eq(add(x,y),mul(l,m)),finalProof)

// For L=floor(p/2) and M=floor(q/2), both lattice boundary inequalities
// follow purely from the PA division graph. No floor monotonicity premise.
const pPos=apply('nat_prime_pos',[p])
const qPos=pos(q,intro(mp(dvd(p,q),'hyp',witness(0,rw(q,0,'hyp','ring')))))
const ltConvert=(a,b,x,y,proof)=>change(t=>lt(t,b),x,a,'ring',change(t=>lt(x,t),y,b,'ring',proof))
const halfLt=()=>{
 const leTwo=lowerQ(p,2,l)
 const big=ltConvert(p,mul(2,p),mul(1,p),mul(2,p),timesLt(1,2,p,p,witness(0),pPos,refl(p)))
 return notLe(p,l,intro(conflict(p,mul(2,p),big,trans(mul(2,p),mul(2,l),p,times(2,2,p,l,refl(2),'hyp'),leTwo))))
}
const halfCross=(p,q,l,m,pPositive)=>{
 const lowerP=lowerQ(p,2,l)
 const chain=leLt(mul(mul(2,l),q),mul(p,q),mul(p,mul(2,s(m))),times(mul(2,l),p,q,q,lowerP,refl(q)),
 ltConvert(mul(p,q),mul(p,mul(2,s(m))),mul(q,p),mul(mul(2,s(m)),p),timesLt(q,mul(2,s(m)),p,p,upperQ(q,2,m,posSucc(1),'hyp'),pPositive,refl(p))))
 return apply('rp_mul_lt_cancel',[mul(l,q),mul(p,s(m)),2],[ltConvert(mul(mul(l,q),2),mul(mul(p,s(m)),2),mul(mul(2,l),q),mul(p,mul(2,s(m))),chain)])
}
const fullHs=[Pr(p),neg(dvd(p,q)),Q(p,2,l),Q(q,2,m),F(p,q,l,x),F(q,p,m,y)]
const rectangle=apply('scope_qr_lattice_rectangle',[p,q,l,m,a,b,c,d,x,y],['hyp',qPos,'hyp',halfLt(),'hyp','hyp','hyp','hyp','hyp','hyp',halfCross(p,q,l,m,pPos),halfCross(q,p,m,l,qPos)])
lemma('scope_qr_floor_half_identity',[p,q,l,m,x,y],fullHs,eq(add(x,y),mul(l,m)),readTrace(leftR,l,x,a,b,readTrace(rightR,m,y,c,d,rectangle)))
const id=process.env.QR_LATTICE_STAGE??'scope_qr_floor_half_identity'
if(!process.env.QR_LATTICE_LIB)await finish(id==='basic'?'scope_qr_lattice_left':id,'.work/quadratic-reciprocity')
