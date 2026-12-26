import '../tools/proofs.mjs'
import './cyclic-odd-prime-power-classification-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,pack,lower} from '../tools/calculus.mjs'
import {zero,refl,strict,ne,posSucc,change,ltLe,leLt,weaken,succLe,unsucc,conflict,eqLE,fromEq,timesLt,posMul,cancelMulLt,times,trans,notLt,opposite,prev,posPred,plus} from '../tools/order.mjs'
import {power as P,modEq as M,odd as O,even as E} from '../tools/graphs.mjs'
import {prime as Pr,either} from '../tools/sequence.mjs'
import {forward,reverse,pos,iff} from '../tools/divisibility.mjs'
import {bound} from '../tools/prime.mjs'
import {powPos} from '../tools/fact.mjs'
import {zeroPower,onePower,peelPower} from '../tools/power.mjs'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const [n,k,t,p,e,Q,g,h,x,y,z,A,B,X,Y,V]=vars('n half quarter prime exponent power gen inverse x y z A B X Y temp')
const lift=(t,env=[])=>{if(Array.isArray(t)){if(t[0]==='v')return env[t[1]];if(t[0]==='all'||t[0]==='ex'){const q=v('binder');return (t[0]==='all'?all:ex)(q,lift(t[1],[q,...env]))}return t.map(a=>lift(a,env))}return t}
const oddRaw=JSON.parse(readFileSync('.work/cyclic-odd-classification-exact/original-full-target.json'));
const fourRaw=JSON.parse(readFileSync('.work/cyclic-four-mul-exact/original-full-target.json'));
const doubleRaw=JSON.parse(readFileSync('.work/zmod-cyclic-odd-double-checked/task.json'))[1];
const zeroRaw=JSON.parse(readFileSync('.work/zmod-cyclic-zero-checked/task.json'))[1];
const oddCert=lift(oddRaw),fourCert=lift(fourRaw),doubleCert=lift(doubleRaw),zeroCert=lift(zeroRaw)
const U=(m,x,y)=>conj(lt(x,m),lt(y,m),M(m,mul(x,y),1))
const Reach=(m,g,h,x)=>{const [k,z]=vars('exponent value');return exists([k,z],either(and(P(g,k,z),M(m,z,x)),and(P(h,k,z),M(m,z,x))))}
const Cyc=m=>{const [g,h,x,y]=vars('generator inverse unit unitInverse');return exists([g,h],and(U(m,g,h),every([x,y],imp(U(m,x,y),Reach(m,g,h,x)))))}
const Rep=n=>{const [p,e]=vars('prime exponent');return exists([p,e],conj(Pr(p),O(p),P(p,e,n)))}
const Bound=n=>{const [p,e]=vars('bounded prime exponent');return exists([p,e],conj(le(p,n),le(e,n),Pr(p),O(p),P(p,e,n)))}
const RepB=n=>either(eq(n,1),Bound(n))
const oddFull=n=>and(iff(Cyc(n),Rep(n)),imp(Cyc(n),RepB(n)))
const FullGraph=m=>either(and(eq(m,0),zeroCert),and(neg(eq(m,0)),Cyc(m)))
const Small=n=>either(eq(n,0),eq(n,1))
assert.deepEqual(lower(all(n,imp(O(n),oddFull(n)))),oddRaw)
assert.deepEqual(lower(all(n,iff(FullGraph(mul(4,n)),Small(n)))),fourRaw)
const doubleAt=n=>lift(doubleRaw[1][2],[n]);assert.deepEqual(lower(all(n,imp(O(n),doubleAt(n)))),doubleRaw)
const oddAt=n=>invoke([A],[O(A)],oddFull(A),[n],['hyp'],'hyp')
const oddToBound=n=>mp(Cyc(n),right(iff(Cyc(n),Rep(n)),oddAt(n)),'hyp')
const oddFromRep=n=>reverse(Cyc(n),Rep(n),left(imp(Cyc(n),RepB(n)),oddAt(n)),'hyp')
const fourAt=n=>spec(A,iff(FullGraph(mul(4,A)),Small(A)),n,'hyp')
const doublePair=n=>mp(O(n),spec(A,imp(O(A),doubleAt(A)),n,'hyp'),'hyp')
const dIff=n=>{const f=doubleAt(n);return right(f[2][1],right(f[1],doublePair(n)))}
const dToSmall=n=>left(imp(Cyc(n),Cyc(mul(2,n))),dIff(n))
const dToBig=n=>right(imp(Cyc(mul(2,n)),Cyc(n)),dIff(n))
const graphFromCyc=n=>intro(both('hyp','hyp'))
const cycFromGraph=n=>right(neg(eq(n,0)),mp(neg(and(eq(n,0),zeroCert)),'hyp',intro(mp(eq(n,0),'hyp',left(zeroCert,'hyp')))))
lemma('cyclic_fullgraph_pos_forward',[n],[neg(eq(n,0)),FullGraph(n)],Cyc(n),cycFromGraph(n))
lemma('cyclic_fullgraph_pos_reverse',[n],[neg(eq(n,0)),Cyc(n)],FullGraph(n),graphFromCyc(n))
const oddPowAt=k=>all(z,imp(P(p,k,z),O(z)))
const oddPowBase=gen(z,intro(change(O,1,z,sym(zeroPower(p,z)),witness(0,'ring'))))
const oPrev=invoke([X],[P(p,k,X)],O(X),[Q])
const oStep=gen(z,intro(peelPower(p,k,z,Q,change(O,mul(Q,p),z,sym(),reverse(O(mul(Q,p)),and(O(Q),O(p)),use('nat_odd_mul',Q,p),both(oPrev,'hyp'))))))
lemma('cyclic_odd_power',[p],[O(p)],all(k,oddPowAt(k)),induct(k,oddPowBase,oStep))
const OPair=(n,p,e,Q)=>conj(Pr(p),O(p),le(1,e),P(p,e,Q),either(eq(n,Q),eq(n,mul(2,Q))))
const RepAny=n=>{const [p,e,Q]=vars('prime exponent power');return exists([p,e,Q],OPair(n,p,e,Q))}
const RepAnyB=n=>{const [p,e,Q]=vars('bounded prime exponent power');return exists([p,e,Q],conj(le(p,n),le(e,n),OPair(n,p,e,Q)))}
const Class=(n,R)=>either(eq(n,0),either(eq(n,1),either(eq(n,2),either(eq(n,4),R(n)))))
const smallCase=i=>{const k=[0,1,2,4][i];let p=intro(absurd(mp(eq(n,k),'hyp','hyp')));for(let j=0;j<i;j++)p=intro(p);return p}
const otherCase=body=>intros(4,body)
const expNZ=(n,p,e)=>intro(mp(eq(n,1),'hyp',zeroPower(p,n,change(t=>P(p,t,n),e,0,'hyp','hyp'))))
const oddBoundAt=n=>mp(neg(eq(n,1)),oddToBound(n),'hyp')
const oddRepProof=obtainAll([p,e],conj(le(p,n),le(e,n),Pr(p),O(p),P(p,e,n)),oddBoundAt(n),unpack([le(p,n),le(e,n),Pr(p),O(p),P(p,e,n)],'hyp',otherCase(witnesses([p,e,n],pack('hyp','hyp',pack('hyp','hyp',pos(e,expNZ(n,p,e)),'hyp',intro(absurd(mp(eq(n,n),'hyp','rfl')))))))))
const neqK1=intro(mp(eq(n,2),'hyp',via(add(k,k),'hyp',add(1,k),congr(t,add(t,k),k,1),add(1,1),congr(t,add(1,t),k,1),'ring')))
const kLe=change(t=>le(k,t),add(k,k),n,sym(),plus(k,k,0,k,refl(k),zero(k))) // adjust left k+0 by ring
const kLeTrue=change(t=>le(t,n),add(k,0),k,'ring',change(t=>le(add(k,0),t),add(k,k),n,sym(),plus(k,k,0,k,refl(k),zero(k))))
const twoEq=via(add(k,k),'hyp','ring')
const reduceOdd=have(Cyc(mul(2,k)),change(Cyc,n,mul(2,k),twoEq,'hyp'),have(Cyc(k),mp(Cyc(mul(2,k)),dToSmall(k),'hyp'),have(neg(eq(k,1)),neqK1,obtainAll([p,e],conj(le(p,k),le(e,k),Pr(p),O(p),P(p,e,k)),oddBoundAt(k),unpack([le(p,k),le(e,k),Pr(p),O(p),P(p,e,k)],'hyp',otherCase(witnesses([p,e,k],pack(trans(p,k,n,'hyp',kLeTrue),trans(e,k,n,'hyp',kLeTrue),pack('hyp','hyp',pos(e,expNZ(k,p,e)),'hyp',intro(twoEq))))))))))
const fourEq=via(add(k,k),'hyp',add(add(t,t),k),congr(V,add(V,k),k,add(t,t)),add(add(t,t),add(t,t)),congr(V,add(add(t,t),V),k,add(t,t)),'ring')
const noT0=intro(mp(eq(n,0),'hyp',via(mul(4,t),fourEq,mul(4,0),congr(V,mul(4,V),t,0),'ring')))
const noT1=intro(mp(eq(n,4),'hyp',via(mul(4,t),fourEq,mul(4,1),congr(V,mul(4,V),t,1),'ring')))
const fourImpossible=obtain(t,eq(k,add(t,t)),'hyp',have(Small(t),forward(FullGraph(mul(4,t)),Small(t),fourAt(t),change(FullGraph,n,mul(4,t),fourEq,'hyp')),absurd(mp(eq(t,1),noT1,mp(neg(eq(t,0)),'hyp',noT0)))))
const evenRepProof=obtain(k,eq(n,add(k,k)),'hyp',cases(Class(n,RepAnyB),O(k),reduceOdd,have(E(k),forward(neg(O(k)),E(k),use('nat_not_odd_iff_even',k),'hyp'),fourImpossible)))
const nontrivForward=have(Cyc(n),apply('cyclic_fullgraph_pos_forward',[n]),cases(Class(n,RepAnyB),O(n),oddRepProof,have(E(n),forward(neg(O(n)),E(n),use('nat_not_odd_iff_even',n),'hyp'),evenRepProof)))
const forwardProof=cases(Class(n,RepAnyB),eq(n,0),smallCase(0),cases(Class(n,RepAnyB),eq(n,1),smallCase(1),cases(Class(n,RepAnyB),eq(n,2),smallCase(2),cases(Class(n,RepAnyB),eq(n,4),smallCase(3),nontrivForward))))
lemma('cyclic_class_bound_forward',[n],[oddCert,fourCert,doubleCert,FullGraph(n)],Class(n,RepAnyB),forwardProof)
const classRest=()=>mp(neg(eq(n,4)),mp(neg(eq(n,2)),mp(neg(eq(n,1)),mp(neg(eq(n,0)),'hyp','hyp'),'hyp'),'hyp'),'hyp')
const unbounded=obtainAll([p,e,Q],conj(le(p,n),le(e,n),OPair(n,p,e,Q)),classRest(),unpack([le(p,n),le(e,n),OPair(n,p,e,Q)],'hyp',otherCase(witnesses([p,e,Q],'hyp'))))
const forgetBounds=cases(Class(n,RepAny),eq(n,0),smallCase(0),cases(Class(n,RepAny),eq(n,1),smallCase(1),cases(Class(n,RepAny),eq(n,2),smallCase(2),cases(Class(n,RepAny),eq(n,4),smallCase(3),unbounded))))
lemma('cyclic_class_bound_to_plain',[n],[Class(n,RepAnyB)],Class(n,RepAny),forgetBounds)
const graphFromFour0=reverse(FullGraph(mul(4,0)),Small(0),fourAt(0),intro(absurd(mp(eq(0,0),'hyp','rfl'))))
const graphFromFour1=reverse(FullGraph(mul(4,1)),Small(1),fourAt(1),intro('rfl'))
const graph0=change(FullGraph,mul(4,0),n,via(0,'ring',sym()),graphFromFour0)
const graph4=change(FullGraph,mul(4,1),n,via(4,'ring',sym()),graphFromFour1)
const rep1=witnesses([3,0],pack(use('cyclic_prime_three'),witness(1,'ring'),use('power_start',3)))
const cyc1=have(O(1),witness(0,'ring'),have(Rep(1),rep1,oddFromRep(1)))
const posNe1=intro(mp(eq(0,1),ne(0,1,posSucc(0)),sym()))
const posNe2=intro(mp(eq(0,2),ne(0,2,witness(1,'ring')),sym()))
const graph1=change(FullGraph,1,n,sym(),apply('cyclic_fullgraph_pos_reverse',[1],[posNe1,cyc1]))
const cyc2=have(O(1),witness(0,'ring'),change(Cyc,mul(2,1),2,'ring',mp(Cyc(1),dToBig(1),cyc1)))
const graph2=change(FullGraph,2,n,sym(),apply('cyclic_fullgraph_pos_reverse',[2],[posNe2,cyc2]))
const qpPos=powPos(p,e,Q,ltLe(0,2,p,witness(1,'ring'),bound(p)),'hyp')
const qNZ=intro(mp(eq(0,Q),ne(0,Q,qpPos),sym()))
const dqNZ=intro(mp(eq(0,mul(2,Q)),ne(0,mul(2,Q),posMul(2,Q,witness(1,'ring'),qpPos)),sym()))
const qOdd=invoke([X],[P(p,e,X)],O(X),[Q],['hyp'],spec(A,all(X,imp(P(p,A,X),O(X))),e,apply('cyclic_odd_power',[p])))
const qRep=witnesses([p,e],pack('hyp','hyp','hyp'))
const qGraph=apply('cyclic_fullgraph_pos_reverse',[Q],[qNZ,'hyp'])
const dqGraph=apply('cyclic_fullgraph_pos_reverse',[mul(2,Q)],[dqNZ,mp(Cyc(Q),dToBig(Q),'hyp')])
const general=obtainAll([p,e,Q],OPair(n,p,e,Q),classRest(),unpack([Pr(p),O(p),le(1,e),P(p,e,Q),either(eq(n,Q),eq(n,mul(2,Q)))],'hyp',have(O(Q),qOdd,have(Rep(Q),qRep,have(Cyc(Q),oddFromRep(Q),cases(FullGraph(n),eq(n,Q),change(FullGraph,Q,n,sym(),qGraph),have(eq(n,mul(2,Q)),mp(neg(eq(n,Q)),'hyp','hyp'),change(FullGraph,mul(2,Q),n,sym(),dqGraph))))))))
const fromClass=cases(FullGraph(n),eq(n,0),graph0,cases(FullGraph(n),eq(n,1),graph1,cases(FullGraph(n),eq(n,2),graph2,cases(FullGraph(n),eq(n,4),graph4,general))))
lemma('cyclic_class_plain_reverse',[n],[oddCert,fourCert,doubleCert,Class(n,RepAny)],FullGraph(n),fromClass)
const fullClassification=n=>and(iff(FullGraph(n),Class(n,RepAny)),imp(FullGraph(n),Class(n,RepAnyB)))
const toClass=intro(apply('cyclic_class_bound_to_plain',[n],[apply('cyclic_class_bound_forward',[n])]))
lemma('scope_cyclic_full_classification',[n],[oddCert,fourCert,doubleCert],fullClassification(n),both(both(toClass,intro(apply('cyclic_class_plain_reverse',[n]))),intro(apply('cyclic_class_bound_forward',[n]))))
lemma('scope_cyclic_full_classification_terminal',[],[oddCert,fourCert,doubleCert],all(n,fullClassification(n)),gen(n,apply('scope_cyclic_full_classification',[n])))
const forwardFormula=all(n,imp(FullGraph(n),Class(n,RepAnyB)))
const backwardFormula=all(n,imp(Class(n,RepAny),FullGraph(n)))
lemma('scope_cyclic_full_forward_block',[],[oddCert,fourCert,doubleCert],forwardFormula,gen(n,intro(apply('cyclic_class_bound_forward',[n]))))
lemma('scope_cyclic_full_backward_block',[],[oddCert,fourCert,doubleCert],backwardFormula,gen(n,intro(apply('cyclic_class_plain_reverse',[n]))))
const ff=lift(lower(forwardFormula)),bbf=lift(lower(backwardFormula))
const atF=invoke([A],[FullGraph(A)],Class(A,RepAnyB),[n],['hyp'],'hyp')
const atB=invoke([A],[Class(A,RepAny)],FullGraph(A),[n],['hyp'],'hyp')
lemma('scope_cyclic_full_final',[],[ff,bbf],all(n,fullClassification(n)),gen(n,both(both(intro(apply('cyclic_class_bound_to_plain',[n],[atF])),intro(atB)),intro(atF))))
