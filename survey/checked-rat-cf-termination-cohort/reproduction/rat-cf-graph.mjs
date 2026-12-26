import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,invoke,induct,absurd,cases,spec} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,cancel,conflict,strict,ne,ltLe,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,succLe,posSucc} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {remainder as R} from '../tools/graphs.mjs'
import {entry,modulus} from '../tools/sequence.mjs'
import {pair} from '../tools/matrix.mjs'
import '../tools/division.mjs'
import {remWitness} from '../tools/division.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
const [a,b,x,y,z,w,r,t,i,j,n,A,B,C,D,P,Q,X,Y,Z,H,K,L]=vars('a b x y z w r t i j n A B C D P Q X Y Z H K L')
const nil=(x,y)=>and(eq(x,0),eq(y,0))
const live=(b,a,x,y)=>and(R(b,a,x),eq(y,a))
const parts=(a,b,x,y)=>[imp(eq(a,0),nil(x,y)),imp(eq(b,0),nil(x,y)),impl(lt(0,a),lt(0,b),live(b,a,x,y))]
export const Step=(a,b,x,y)=>conj(...parts(a,b,x,y))
const contradiction=(e,h)=>absurd(mp(eq(0,e),ne(0,e,h),sym()))
const impossibleA=intros(2,contradiction(a,'hyp'))
const impossibleB=intros(2,contradiction(b,'hyp'))
const zeroStepA=pack(intro(both('rfl','rfl')),intro(both('rfl','rfl')),impossibleA)
const zeroStepB=pack(intro(both('rfl','rfl')),intro(both('rfl','rfl')),impossibleB)
const goal=exists([x,y],Step(a,b,x,y))
const positiveStep=have(lt(0,a),pos(a),have(lt(0,b),pos(b),
  obtain(x,R(b,a,x),use('remainder_total',b,a),witnesses([x,a],pack(intro(contradiction(a,'hyp')),intro(contradiction(b,'hyp')),intros(2,both('hyp','rfl')))))))
lemma('cf_step_total',[a,b],[],goal,cases(goal,eq(a,0),witnesses([0,0],zeroStepA),cases(goal,eq(b,0),witnesses([0,0],zeroStepB),positiveStep)))
const zA=(a,b,x,y)=>mp(eq(a,0),left(and(parts(a,b,x,y)[1],parts(a,b,x,y)[2])))
const zB=(a,b,x,y)=>mp(eq(b,0),left(parts(a,b,x,y)[2],right(parts(a,b,x,y)[0])))
const sPos=(a,b,x,y)=>ap(right(parts(a,b,x,y)[1],right(parts(a,b,x,y)[0])),[lt(0,a),'hyp'],[lt(0,b),'hyp'])
const neqOut=(proof,eqHyp)=>intro(unpack([eq(x,0),eq(y,0)],proof,mp(eq(0,y),ne(0,y),sym())))
const aPos=pos(a,neqOut(zA(a,b,x,y),eq(a,0)))
const bPos=pos(b,neqOut(zB(a,b,x,y),eq(b,0)))
const remSmall=(b,a,x)=>{const k=v('quotient');return left(ex(k,eq(add(mul(a,k),x),b)),remWitness(b,a,x))}
lemma('cf_step_positive',[a,b,x,y],[Step(a,b,x,y),lt(0,y)],conj(lt(0,a),lt(0,b),lt(x,a),eq(y,a)),
 have(lt(0,a),aPos,have(lt(0,b),bPos,unpack([R(b,a,x),eq(y,a)],sPos(a,b,x,y),pack('hyp','hyp',remSmall(b,a,x),'hyp')))))
const sameZero=(p,q)=>unpack([eq(x,0),eq(y,0)],p,unpack([eq(z,0),eq(w,0)],q,both(via(0,'hyp',sym()),via(0,'hyp',sym()))))
const uniqueGoal=and(eq(x,z),eq(y,w))
lemma('cf_step_unique',[a,b,x,y,z,w],[Step(a,b,x,y),Step(a,b,z,w)],uniqueGoal,
 cases(uniqueGoal,eq(a,0),sameZero(zA(a,b,x,y),zA(a,b,z,w)),
  cases(uniqueGoal,eq(b,0),sameZero(zB(a,b,x,y),zB(a,b,z,w)),
   have(lt(0,a),pos(a),have(lt(0,b),pos(b),unpack([R(b,a,x),eq(y,a)],sPos(a,b,x,y),
    unpack([R(b,a,z),eq(w,a)],sPos(a,b,z,w),both(apply('remainder_unique',[b,a,x,z]),via(a,'hyp',sym())))))))))
const edgeParts=(X,Y,a,b,x,y)=>[eq(X,pair(a,b)),eq(Y,pair(x,y)),Step(a,b,x,y)]
const Edge=(X,Y)=>{let [a,b,x,y]=vars('sourceA sourceB destA destB');return exists([a,b,x,y],conj(...edgeParts(X,Y,a,b,x,y)))}
const openEdge=(X,Y,a,b,x,y,body,h='hyp')=>obtainAll([a,b,x,y],conj(...edgeParts(X,Y,a,b,x,y)),h,unpack(edgeParts(X,Y,a,b,x,y),'hyp',body))
lemma('cf_edge_build',[a,b,x,y],[Step(a,b,x,y)],Edge(pair(a,b),pair(x,y)),witnesses([a,b,x,y],pack('rfl','rfl','hyp')))
const pairInj=(a,b,x,y,d='hyp')=>mp(eq(pair(a,b),pair(x,y)),use('pair_inj',a,b,x,y),d)
const stepRepl=(a,b,x,y,A,B,C,D)=>change(k=>Step(k,b,x,y),A,a,sym(),change(k=>Step(A,k,x,y),B,b,sym(),change(k=>Step(A,B,k,y),C,x,sym(),change(k=>Step(A,B,C,k),D,y,sym(),'hyp'))))
lemma('cf_edge_read',[a,b,x,y],[Edge(pair(a,b),pair(x,y))],Step(a,b,x,y),openEdge(pair(a,b),pair(x,y),A,B,C,D,
 unpack([eq(a,A),eq(b,B)],pairInj(a,b,A,B),unpack([eq(x,C),eq(y,D)],pairInj(x,y,C,D),stepRepl(a,b,x,y,A,B,C,D)))))
const rule=(A,B,n)=>{let [i,x,y]=vars('idx prior next');return every([i,x,y],impl(lt(i,n),entry(A,B,i,x),entry(A,B,s(i),y),Edge(x,y)))}
const traceParts=(X,Y,n,A,B)=>[entry(A,B,0,X),entry(A,B,n,Y),rule(A,B,n)]
const Trace=(X,Y,n)=>{let [A,B]=vars('code stride');return exists([A,B],conj(...traceParts(X,Y,n,A,B)))}
const openTrace=(X,Y,n,A,B,body,h='hyp')=>obtainAll([A,B],conj(...traceParts(X,Y,n,A,B)),h,unpack(traceParts(X,Y,n,A,B),'hyp',body))
const at=(A,B,n,i,x,y,p='hyp',q='hyp',r='hyp',h='hyp')=>{let [j,u,w]=vars('idx prev next');return invoke([j,u,w],[lt(j,n),entry(A,B,j,u),entry(A,B,s(j),w)],Edge(u,w),[i,x,y],[p,q,r],h)}
const self=both(change(k=>lt(X,k),s(X),modulus(X,0),'ring',refl(s(X))),witness(0,'ring'))
const empty=gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i)))))
lemma('cf_trace_base',[X],[],Trace(X,X,0),witnesses([X,X],pack(self,self,empty)))
lemma('cf_trace_zero',[X,Y],[Trace(X,Y,0)],eq(X,Y),openTrace(X,Y,0,A,B,sameEntry(A,B,0,X,Y)))
const restrict=gens([i,x,y],intros(3,at(A,B,s(n),i,x,y,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
const peel=witness(Z,both(witnesses([A,B],pack('hyp','hyp',restrict)),at(A,B,s(n),n,Z,Y,refl(s(n)))))
lemma('cf_trace_peel',[X,Y,n],[Trace(X,Y,s(n))],ex(Z,and(Trace(X,Z,n),Edge(Z,Y))),openTrace(X,Y,s(n),A,B,obtain(Z,entry(A,B,n,Z),readEntry(A,B,n),peel)))
const prevEntry=(i,x,p)=>readBack(A,B,C,D,s(n),i,x,'hyp',p,'hyp')
const early=have(lt(i,n),strict(i,n,unsucc(i,n)),at(A,B,n,i,x,y,'hyp',prevEntry(i,x,ltLe(i,n,s(n),'hyp',use('le_succ',n))),prevEntry(s(i),y,succLe(s(i),n,'hyp'))))
const lastX=sameEntry(C,D,n,Z,x,copyEntry(A,B,C,D,s(n),n,Z,refl(s(n))),change(k=>entry(C,D,k,x),i,n,'hyp','hyp'))
const lastY=sameEntry(C,D,s(n),Y,y,'hyp',change(k=>entry(C,D,s(k),y),i,n,'hyp','hyp'))
const last=change(k=>Edge(k,y),Z,x,lastX,change(k=>Edge(Z,k),Y,y,lastY,'hyp'))
const extended=gens([i,x,y],intros(3,cases(Edge(x,y),eq(i,n),last,early)))
lemma('cf_trace_extend',[X,Z,Y,n],[Trace(X,Z,n),Edge(Z,Y)],Trace(X,Y,s(n)),openTrace(X,Z,n,A,B,appendCode(A,B,s(n),Y,C,D,witnesses([C,D],pack(copyEntry(A,B,C,D,s(n),0,X,posSucc(n)),'hyp',extended)))))
export const CF=(a,b,n,x,y)=>Trace(pair(a,b),pair(x,y),n)
const stepGraph=(a,b,n,x,y,z,w)=>and(CF(a,b,n,z,w),Step(z,w,x,y))
const coordinatePeel=have(and(eq(x,C),eq(y,D)),pairInj(x,y,C,D),unpack([eq(x,C),eq(y,D)],'hyp',
 witnesses([A,B],both(change(k=>Trace(pair(a,b),k,n),Z,pair(A,B),'hyp','hyp'),
  change(k=>Step(A,B,k,y),C,x,sym(),change(k=>Step(A,B,C,k),D,y,sym(),'hyp'))))))
lemma('cf_pair_peel',[a,b,n,x,y],[CF(a,b,s(n),x,y)],exists([z,w],stepGraph(a,b,n,x,y,z,w)),
 obtain(Z,and(Trace(pair(a,b),Z,n),Edge(Z,pair(x,y))),apply('cf_trace_peel',[pair(a,b),pair(x,y),n]),
 unpack([Trace(pair(a,b),Z,n),Edge(Z,pair(x,y))],'hyp',openEdge(Z,pair(x,y),A,B,C,D,coordinatePeel))))
lemma('cf_pair_zero',[a,b,x,y],[CF(a,b,0,x,y)],and(eq(a,x),eq(b,y)),pairInj(a,b,x,y,apply('cf_trace_zero',[pair(a,b),pair(x,y)])))
lemma('cf_pair_extend',[a,b,n,x,y,z,w],[CF(a,b,n,x,y),Step(x,y,z,w)],CF(a,b,s(n),z,w),apply('cf_trace_extend',[pair(a,b),pair(x,y),pair(z,w),n],['hyp',apply('cf_edge_build',[x,y,z,w])]))
const total=n=>exists([x,y],CF(a,b,n,x,y))
const totalBase=witnesses([a,b],use('cf_trace_base',pair(a,b)))
const totalNext=obtainAll([x,y],CF(a,b,n,x,y),'hyp',obtainAll([z,w],Step(x,y,z,w),use('cf_step_total',x,y),witnesses([z,w],apply('cf_pair_extend',[a,b,n,x,y,z,w]))))
lemma('cf_pair_total',[a,b],[],all(n,total(n)),induct(n,totalBase,totalNext))
const unique=n=>every([x,y,z,w],impl(CF(a,b,n,x,y),CF(a,b,n,z,w),and(eq(x,z),eq(y,w))))
const zeroUnique=gens([x,y,z,w],intros(2,unpack([eq(a,x),eq(b,y)],apply('cf_pair_zero',[a,b,x,y]),unpack([eq(a,z),eq(b,w)],apply('cf_pair_zero',[a,b,z,w]),both(via(a,sym(),'hyp'),via(b,sym(),'hyp'))))))
const peelPair=(x,y,r,t,body)=>obtainAll([r,t],stepGraph(a,b,n,x,y,r,t),apply('cf_pair_peel',[a,b,n,x,y]),unpack([CF(a,b,n,r,t),Step(r,t,x,y)],'hyp',body))
const [p1,p2,p3,p4]=vars('priorA priorB priorC priorD')
const prevUnique=invoke([p1,p2,p3,p4],[CF(a,b,n,p1,p2),CF(a,b,n,p3,p4)],and(eq(p1,p3),eq(p2,p4)),[A,B,C,D])
const uniqStep=gens([x,y,z,w],intros(2,peelPair(x,y,A,B,peelPair(z,w,C,D,unpack([eq(A,C),eq(B,D)],prevUnique,
 have(Step(A,B,z,w),change(k=>Step(k,B,z,w),C,A,sym(),change(k=>Step(C,k,z,w),D,B,sym(),'hyp')),apply('cf_step_unique',[A,B,x,y,z,w])))))))
lemma('cf_pair_unique',[a,b],[],all(n,unique(n)),induct(n,zeroUnique,uniqStep))
lemma('cf_pair_succ',[a,b,n,x,y,z,w],[CF(a,b,n,x,y),CF(a,b,s(n),z,w)],Step(x,y,z,w),
 peelPair(z,w,A,B,unpack([eq(x,A),eq(y,B)],invoke([r,t,i,j],[CF(a,b,n,r,t),CF(a,b,n,i,j)],and(eq(r,i),eq(t,j)),[x,y,A,B],['hyp','hyp'],use('cf_pair_unique',a,b,n)),
  change(k=>Step(k,y,z,w),A,x,sym(),change(k=>Step(A,k,z,w),B,y,sym(),'hyp')))))
const bound=n=>every([x,y],impl(CF(a,b,n,x,y),lt(0,y),le(add(x,n),a)))
const bound0=gens([x,y],intros(2,unpack([eq(a,x),eq(b,y)],apply('cf_pair_zero',[a,b,x,y]),fromEq(add(x,0),a,rw(x,a,sym(),'ring')))))
const boundStep=gens([x,y],intros(2,peelPair(x,y,A,B,unpack([lt(0,A),lt(0,B),lt(x,A),eq(y,A)],apply('cf_step_positive',[A,B,x,y]),
 trans(add(x,s(n)),add(A,n),a,convert(add(x,s(n)),add(A,n),add(s(x),n),add(A,n),plus(s(x),A,n,n,'hyp',refl(n))),invoke([r,t],[CF(a,b,n,r,t),lt(0,t)],le(add(r,n),a),[A,B]))))))
lemma('cf_pair_bound',[a,b],[],all(n,bound(n)),induct(n,bound0,boundStep))
lemma('cf_pair_decrease',[a,b,n,x,y,z,w],[CF(a,b,n,x,y),CF(a,b,s(n),z,w),lt(0,w)],lt(z,x),
 unpack([lt(0,x),lt(0,y),lt(z,x),eq(w,x)],apply('cf_step_positive',[x,y,z,w],[apply('cf_pair_succ',[a,b,n,x,y,z,w]),'hyp']),'hyp'))
const [sx,sy]=vars('stopA stopB');const stop=exists([sx,sy],and(CF(a,b,s(a),sx,sy),eq(sy,0)))
const impossible=have(lt(0,y),pos(y),absurd(conflict(a,add(x,s(a)),convert(s(a),add(x,s(a)),s(a),add(s(a),x),witness(x,'rfl')),invoke([r,t],[CF(a,b,s(a),r,t),lt(0,t)],le(add(r,s(a)),a),[x,y],['hyp','hyp'],use('cf_pair_bound',a,b,s(a))))))
lemma('cf_pair_terminates',[a,b],[],stop,obtainAll([x,y],CF(a,b,s(a),x,y),use('cf_pair_total',a,b,s(a)),cases(stop,eq(y,0),witnesses([x,y],both('hyp','hyp')),impossible)))
