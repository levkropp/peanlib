import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases,request,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt} from '../tools/order.mjs'
import {entry,modulus} from '../tools/sequence.mjs'
import {division as D} from '../tools/graphs.mjs'
import {pair} from '../tools/matrix.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry,prefix} from '../tools/append.mjs'
import {pos,iff} from '../tools/divisibility.mjs'
import {prover,saveResult,installReplayArtifacts} from '../tools/prover.mjs'
// State coordinates: r,s+,s-,t+,t-,b,u+,u-,v+,v-. Coefficients are arbitrary differences;
// the update computes a pair of natural sums, preserving their integer value exactly.
const fresh=(n,p='field')=>Array.from({length:n},(_,i)=>v(p+i));
const tuple=xs=>xs.length===1?xs[0]:pair(tuple(xs.slice(0,Math.floor(xs.length/2))),tuple(xs.slice(Math.floor(xs.length/2))));
const upd=(a,q,R)=>[R,add(a[6],mul(q,a[2])),add(a[7],mul(q,a[1])),add(a[8],mul(q,a[4])),add(a[9],mul(q,a[3])),a[0],a[1],a[2],a[3],a[4]];
const leafEq=(a,b,d='hyp')=>{if(a.length===1)return [d];const n=Math.floor(a.length/2),al=tuple(a.slice(0,n)),ar=tuple(a.slice(n)),bl=tuple(b.slice(0,n)),br=tuple(b.slice(n));const e=mp(eq(pair(al,ar),pair(bl,br)),use('pair_inj',al,ar,bl,br),d);return [...leafEq(a.slice(0,n),b.slice(0,n),left(eq(ar,br),e)),...leafEq(a.slice(n),b.slice(n),right(eq(al,bl),e))]};
const A=fresh(10,'a'),B=fresh(10,'b');const coordinateEqs=(a,b)=>a.map((x,i)=>eq(x,b[i]));
lemma('xgcd_state_inj',[...A,...B],[eq(tuple(A),tuple(B))],conj(...coordinateEqs(A,B)),pack(...leafEq(A,B)));
const fields=(a,q,R,X,Y)=>[eq(X,tuple(a)),eq(Y,tuple(upd(a,q,R))),lt(0,a[0]),D(a[5],a[0],q,R)];
const Step=(X,Y)=>{const a=fresh(10,'state'),q=v('quot'),R=v('rem');return exists([...a,q,R],conj(...fields(a,q,R,X,Y)))};
const unpackStep=(X,Y,a,q,R,body,d='hyp')=>obtainAll([...a,q,R],conj(...fields(a,q,R,X,Y)),d,unpack(fields(a,q,R,X,Y),'hyp',body));
const Terminal=X=>{const a=fresh(9,'terminal');return exists(a,eq(X,tuple([0,...a])))};
const TerminalAt=(X,a,body,d='hyp')=>obtainAll(a,eq(X,tuple([0,...a])),d,body);
const [X,Y,Z,q,R,q2,R2,n,i,j,x,y,a,b,c,d,m,t]=vars('stateX stateY stateZ quotient remainder q2 R2 n i j x y code stride newCode newStride m temp');
const injAB=apply('xgcd_state_inj',[...A,...B],[via(X,sym(),'hyp')]);
const d2=change(v=>D(v,A[0],q2,R2),B[5],A[5],sym(),change(v=>D(B[5],v,q2,R2),B[0],A[0],sym(),'hyp'));
const divUni=apply('division_unique',[A[5],A[0],q,R,q2,R2],['hyp',d2]);
const rewritten=[...coordinateEqs(A,B),eq(q,q2),eq(R,R2)];
const rewTuple= [...A,q,R].reduceRight((f,x,i)=>i===5?f:rw(x,[...B,q2,R2][i],'hyp',f),'rfl');
const sameOut=via(tuple(upd(A,q,R)),'hyp',tuple(upd(B,q2,R2)),rewTuple,sym());
const stepUnique=unpackStep(X,Y,A,q,R,unpackStep(X,Z,B,q2,R2,unpack(coordinateEqs(A,B),injAB,unpack([eq(q,q2),eq(R,R2)],divUni,sameOut))));
lemma('xgcd_step_unique',[X,Y,Z],[Step(X,Y),Step(X,Z)],eq(Y,Z),stepUnique);
const T=fresh(9,'terminalA'),zeroA=[0,...T];
const injTerm=apply('xgcd_state_inj',[...A,...zeroA],[via(X,sym(),'hyp')]);
const noStep=TerminalAt(X,T,unpackStep(X,Y,A,q,R,unpack(coordinateEqs(A,zeroA),injTerm,mp(lt(0,0),use('lt_irrefl',0),change(v=>lt(0,v),A[0],0,'hyp','hyp')))));
lemma('xgcd_terminal_no_step',[X,Y],[Terminal(X),Step(X,Y)],'bot',noStep);
const stepRule=(a,b,n)=>{const [i,x,y]=vars('index low high');return every([i,x,y],imp(lt(i,n),imp(entry(a,b,s(i),x),imp(entry(a,b,i,y),Step(x,y)))))};
const traceParts=(X,Y,n,a,b)=>[Terminal(Y),entry(a,b,0,Y),entry(a,b,n,X),stepRule(a,b,n)];
const TraceN=(X,Y,n)=>{const [a,b]=vars('stateCode stateStride');return exists([a,b],conj(...traceParts(X,Y,n,a,b)))};
const Trace=(X,Y)=>{const n=v('length');return ex(n,TraceN(X,Y,n))};
const openTraceN=(X,Y,n,a,b,body,d='hyp')=>obtainAll([a,b],conj(...traceParts(X,Y,n,a,b)),d,unpack(traceParts(X,Y,n,a,b),'hyp',body));
const ruleAt=(a,b,n,i,x,y,p='hyp',h='hyp',g='hyp',d='hyp')=>{const [j,u,w]=vars('idx hi lo');return invoke([j,u,w],[lt(j,n),entry(a,b,s(j),u),entry(a,b,j,w)],Step(u,w),[i,x,y],[p,h,g],d)};
const entrySelf=both(change(v=>lt(X,v),s(X),modulus(X,0),'ring',refl(s(X))),witness(0,'ring'));
const emptyRule=gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i)))));
lemma('xgcd_trace_base',[X],[Terminal(X)],TraceN(X,X,0),witnesses([X,X],pack('hyp',entrySelf,entrySelf,emptyRule)));

const atZero=openTraceN(X,Y,0,a,b,sameEntry(a,b,0,X,Y));
lemma('xgcd_trace_at_zero',[X,Y],[TraceN(X,Y,0)],eq(X,Y),atZero);
const terminalFromZero=openTraceN(X,Y,0,a,b,change(Terminal,Y,X,sym(sameEntry(a,b,0,X,Y)),'hyp'));
lemma('xgcd_trace_zero_terminal',[X,Y],[TraceN(X,Y,0)],Terminal(X),terminalFromZero);
const before=change(v=>lt(m,v),s(m),n,sym(),refl(s(m)));
const high=change(v=>entry(a,b,v,X),n,s(m),'hyp','hyp');
const terminalBad=obtain(m,eq(n,s(m)),prev(n),obtain(Z,entry(a,b,m,Z),readEntry(a,b,m),absurd(apply('xgcd_terminal_no_step',[X,Z],['hyp',ruleAt(a,b,n,m,X,Z,before,high,'hyp')]))));
const atNzero=change(v=>entry(a,b,v,X),n,0,'hyp','hyp');
lemma('xgcd_terminal_tracen',[X,Y,n],[Terminal(X),TraceN(X,Y,n)],eq(X,Y),openTraceN(X,Y,n,a,b,cases(eq(X,Y),eq(n,0),sameEntry(a,b,0,X,Y,atNzero,'hyp'),terminalBad)));
lemma('xgcd_terminal_trace',[X,Y],[Terminal(X),Trace(X,Y)],eq(X,Y),obtain(n,TraceN(X,Y,n),'hyp',apply('xgcd_terminal_tracen',[X,Y,n])));
// Peel the last state of a nonempty reverse-coded trace.
const restricted=gens([i,x,y],intros(3,ruleAt(a,b,s(n),i,x,y,ltLe(i,n,s(n),'hyp',use('le_succ',n)))));
const peelWitness=witness(Z,both(ruleAt(a,b,s(n),n,X,Z,refl(s(n)),'hyp','hyp'),witnesses([a,b],pack('hyp','hyp','hyp',restricted))));
lemma('xgcd_trace_peel',[X,Y,n],[TraceN(X,Y,s(n))],ex(Z,and(Step(X,Z),TraceN(Z,Y,n))),openTraceN(X,Y,s(n),a,b,obtain(Z,entry(a,b,n,Z),readEntry(a,b,n),peelWitness)));
// Extend a reverse trace with one state at the rightmost end. Copying and uniqueness exclude phantom beta entries.
const oldFromNew=(i,x,bound,ent='hyp')=>{const u=v('old value');return obtain(u,entry(a,b,i,u),readEntry(a,b,i),change(v=>entry(a,b,i,v),u,x,sameEntry(c,d,i,u,x,copyEntry(a,b,c,d,s(n),i,u,bound,'hyp'),ent),'hyp'))};
const lowerBound=ltLe(i,n,s(n),strict(i,n,unsucc(i,n)),use('le_succ',n));
const early=have(lt(i,n),strict(i,n,unsucc(i,n)),ruleAt(a,b,n,i,x,y,'hyp',oldFromNew(s(i),x,succLe(s(i),n,'hyp')),oldFromNew(i,y,ltLe(i,n,s(n),'hyp',use('le_succ',n)))));
const lastX=sameEntry(c,d,s(n),X,x,'hyp',change(v=>entry(c,d,s(v),x),i,n,'hyp','hyp'));
const lastY=sameEntry(c,d,n,Z,y,copyEntry(a,b,c,d,s(n),n,Z,refl(s(n))),change(v=>entry(c,d,v,y),i,n,'hyp','hyp'));
const last=change(u=>Step(u,y),X,x,lastX,change(v=>Step(X,v),Z,y,lastY,'hyp'));
const newRule=gens([i,x,y],intros(3,cases(Step(x,y),eq(i,n),last,early)));
const extend=witnesses([c,d],pack('hyp',copyEntry(a,b,c,d,s(n),0,Y,pos(s(n),['nz',n])),'hyp',newRule));
lemma('xgcd_trace_extend',[X,Z,Y,n],[Step(X,Z),TraceN(Z,Y,n)],TraceN(X,Y,s(n)),openTraceN(Z,Y,n,a,b,appendCode(a,b,s(n),X,c,d,extend)));
lemma('xgcd_trace_extend_some',[X,Z,Y],[Step(X,Z),Trace(Z,Y)],Trace(X,Y),obtain(n,TraceN(Z,Y,n),'hyp',witness(s(n),apply('xgcd_trace_extend',[X,Z,Y,n]))));
const impossibleZero=absurd(apply('xgcd_terminal_no_step',[X,Z],[apply('xgcd_trace_zero_terminal',[X,Y],[change(v=>TraceN(X,Y,v),n,0,'hyp','hyp')]),'hyp']));
const peeled=apply('xgcd_trace_peel',[X,Y,m],[change(v=>TraceN(X,Y,v),n,s(m),'hyp','hyp')]);
const pOut=v('peelState');
const forwardBody=obtain(pOut,and(Step(X,pOut),TraceN(pOut,Y,m)),peeled,unpack([Step(X,pOut),TraceN(pOut,Y,m)],'hyp',witness(m,change(v=>TraceN(v,Y,m),pOut,Z,apply('xgcd_step_unique',[X,pOut,Z]),'hyp'))));
lemma('xgcd_trace_step_forward',[X,Z,Y],[Step(X,Z),Trace(X,Y)],Trace(Z,Y),obtain(n,TraceN(X,Y,n),'hyp',cases(Trace(Z,Y),eq(n,0),impossibleZero,obtain(m,eq(n,s(m)),prev(n),forwardBody))));
const funGoal=n=>{const [a,b,c]=vars('initial result1 result2');return every([a,b,c],imp(TraceN(a,b,n),imp(Trace(a,c),eq(b,c))))};
const funBase=gens([X,Y,Z],intros(2,via(X,sym(apply('xgcd_trace_at_zero',[X,Y])),apply('xgcd_terminal_trace',[X,Z],[apply('xgcd_trace_zero_terminal',[X,Y]),'hyp']))));
const [u0,u1,u2]=vars('initial result1 result2');
const inductive=invoke([u0,u1,u2],[TraceN(u0,u1,n),Trace(u0,u2)],eq(u1,u2),[pOut,Y,Z],['hyp',apply('xgcd_trace_step_forward',[X,pOut,Z])]);
const funStep=gens([X,Y,Z],intros(2,obtain(pOut,and(Step(X,pOut),TraceN(pOut,Y,n)),apply('xgcd_trace_peel',[X,Y,n]),unpack([Step(X,pOut),TraceN(pOut,Y,n)],'hyp',inductive))));
lemma('xgcd_trace_functionn',[],[],all(n,funGoal(n)),induct(n,funBase,funStep));
lemma('xgcd_trace_function',[X,Y,Z],[Trace(X,Y),Trace(X,Z)],eq(Y,Z),obtain(n,TraceN(X,Y,n),'hyp',invoke([u0,u1,u2],[TraceN(u0,u1,n),Trace(u0,u2)],eq(u1,u2),[X,Y,Z],[],spec(m,funGoal(m),n,use('xgcd_trace_functionn')))));

lemma('xgcd_terminal_build',T,[],Terminal(tuple([0,...T])),witnesses(T,'rfl'));
lemma('xgcd_step_build',[...A,q,R],[lt(0,A[0]),D(A[5],A[0],q,R)],Step(tuple(A),tuple(upd(A,q,R))),witnesses([...A,q,R],pack('rfl','rfl','hyp','hyp')));
lemma('xgcd_trace_base_some',[X],[Terminal(X)],Trace(X,X),witness(0,apply('xgcd_trace_base',[X])));

import {readFileSync} from 'node:fs'
import {instantiate} from '../tools/calculus.mjs'
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const prior=liftRaw(JSON.parse(readFileSync('.work/xgcd-trace-checked/task.json'))[1]);
const ls=[];let tail=prior;while(Array.isArray(tail)&&tail[0]==='and'){ls.push(tail[1]);tail=tail[2]}ls.push(tail);if(ls.length!==9)throw Error('prior output bundle drift');
const select=(i,fs,d='hyp')=>{for(let j=0;j<i;j++)d=right(fs[j],d);return i===fs.length-1?d:left(conj(...fs.slice(i+1)),d)};
const instantiateFull=(f,values,proof)=>{let formal=[];for(let i=0;i<values.length;i++){formal.push(f.x);f=f.args[0]}return instantiate(formal,f,values,proof)};
const C=fresh(10,'projectionC');
const traceOf=a=>Trace(X,tuple(a));
const stateEq=(a,b)=>ap(instantiateFull(ls[8],[X,tuple(a),tuple(b)],'hyp'),[traceOf(a),'hyp'],[traceOf(b),'hyp']);
const inj=(a,b)=>mp(eq(tuple(a),tuple(b)),instantiateFull(ls[1],[...a,...b],'hyp'),stateEq(a,b));
const outputEq=[eq(A[6],B[6]),eq(A[7],B[7]),eq(A[8],C[8]),eq(A[9],C[9])];
const outProof=have(ls[1],select(1,ls),have(ls[8],select(8,ls),have(conj(...coordinateEqs(A,B)),inj(A,B),have(conj(...coordinateEqs(A,C)),inj(A,C),pack(select(6,coordinateEqs(A,B)),select(7,coordinateEqs(A,B)),select(8,coordinateEqs(A,C)),select(9,coordinateEqs(A,C)))))));
const varsAll=[X,...A,...B,...C],premises=[traceOf(A),traceOf(B),traceOf(C)];
lemma('scope_xgcd_projection',[],[prior],every(varsAll,premises.reduceRight((r,h)=>imp(h,r),conj(...outputEq))),gens(varsAll,intros(3,outProof)));
const proof=request('scope_xgcd_projection'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);const worker=prover([]);try{const r=(await worker.trials(task,[proof[2]])).results[0];console.log('scope',r.ok,JSON.stringify(r.issues?.map(i=>({reason:i.reason,path:i.path,goal:i.goal}))??[]).slice(0,2000));if(process.argv.includes('--verify')&&r.ok){const now=Date.now(),v=await worker.verify(task,proof,{retainArtifacts:true,receiptMode:'legacy'});if(!v.ok)throw Error('official verification failed');saveResult(v,'.work/xgcd-projection-checked');installReplayArtifacts(v,'.work/xgcd-projection-checked');console.log('checked',Date.now()-now,v.evidence.peanis,v.evidence.sha256.task)}}finally{await worker.close()}
