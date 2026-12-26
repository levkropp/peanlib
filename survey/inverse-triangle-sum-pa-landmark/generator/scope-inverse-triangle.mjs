import '../../../tools/proofs.mjs';
import '../../../tools/append.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries,cases,mp} from '../../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,strict,notLe,plus,plusLt,cancel,convert,eqLE,unsucc} from '../../../tools/order.mjs';
import {entry as E} from '../../../tools/sequence.mjs';
import {sameEntry,readEntry} from '../../../tools/entry.mjs';
import {appendCode,copyEntry} from '../../../tools/append.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../../tools/prover.mjs';
const [n,A,B,C,D,i,u,d,x,y,j,a,b,c,e,t,U,V,W,Z]=vars('n numerator stride denominator stride2 i u d x y j a b c e t nextU nextV nextW nextZ');
const kprod=k=>mul(k,s(k));
const nextU=(k,u,d)=>add(mul(kprod(k),u),mul(2,d));
const nextD=(k,d)=>mul(kprod(k),d);
const Form=(k,u,d)=>eq(add(mul(k,u),mul(2,d)),mul(mul(2,k),d));
const Local=(k,u,d,x,y)=>and(imp(eq(k,0),and(eq(x,u),eq(y,d))),imp(lt(0,k),and(eq(x,nextU(k,u,d)),eq(y,nextD(k,d)))));
const Rule=(n,A,B,C,D)=>{const [j,u,d,x,y]=vars('rj ru rd rx ry');return every([j,u,d,x,y],impl(lt(j,n),E(A,B,j,u),E(C,D,j,d),E(A,B,s(j),x),E(C,D,s(j),y),Local(j,u,d,x,y)))};
const Inv=(i,u,d)=>conj(lt(0,d),imp(eq(i,0),eq(u,0)),imp(lt(0,i),Form(i,u,d)));
const At=i=>{const [x,y]=vars('ix iy');return every([x,y],impl(le(i,n),E(A,B,i,x),E(C,D,i,y),Inv(i,x,y)))};
const start=gens([x,y],intros(3,have(eq(x,0),sameEntry(A,B,0,x,0),have(eq(y,1),sameEntry(C,D,0,y,1),pack(change(z=>lt(0,z),1,y,sym(),posSucc(0)),intro('hyp'),intro(absurd(conflict(0,0,'hyp',refl(0)))))))));
const old=invoke([a,b],[le(i,n),E(A,B,i,a),E(C,D,i,b)],Inv(i,a,b),[u,d],[weaken(i,n,'hyp'),'hyp','hyp']);
const stepRule=invoke([j,a,b,c,e],[lt(j,n),E(A,B,j,a),E(C,D,j,b),E(A,B,s(j),c),E(C,D,s(j),e)],Local(j,a,b,c,e),[i,u,d,x,y]);
const zeroRule=mp(eq(i,0),left(imp(lt(0,i),and(eq(x,nextU(i,u,d)),eq(y,nextD(i,d)))),'hyp'),'hyp');
const posRule=mp(lt(0,i),right(imp(eq(i,0),and(eq(x,u),eq(y,d))),'hyp'),'hyp');
const zeroForm=change(z=>Form(s(z),x,y),0,i,sym(),change(z=>Form(1,z,y),0,x,sym(via(u,'hyp','hyp')),'ring'));
const zeroStep=unpack([eq(x,u),eq(y,d)],zeroRule,pack(change(z=>lt(0,z),d,y,sym(),'hyp'),intro(absurd(mp(eq(0,s(i)),ne(0,s(i),posSucc(i)),sym()))),intro(have(eq(u,0),mp(eq(i,0),'hyp','hyp'),zeroForm))));
const posMult=posMul(kprod(i),d,posMul(i,s(i),'hyp',posSucc(i)),'hyp');
const formPos=change(z=>Form(s(i),z,y),nextU(i,u,d),x,sym(),change(z=>Form(s(i),nextU(i,u,d),z),nextD(i,d),y,sym(),via(mul(mul(s(i),s(i)),add(mul(i,u),mul(2,d))),'ring',mul(mul(s(i),s(i)),mul(mul(2,i),d)),congr(t,mul(mul(s(i),s(i)),t),add(mul(i,u),mul(2,d)),mul(mul(2,i),d),mp(lt(0,i),'hyp','hyp')),'ring')));
const positiveStep=unpack([eq(x,nextU(i,u,d)),eq(y,nextD(i,d))],posRule,pack(change(z=>lt(0,z),nextD(i,d),y,sym(),posMult),intro(absurd(mp(eq(0,s(i)),ne(0,s(i),posSucc(i)),sym()))),intro(formPos)));
const step=gens([x,y],intros(3,have(lt(i,n),'hyp',obtain(u,E(A,B,i,u),readEntry(A,B,i),obtain(d,E(C,D,i,d),readEntry(C,D,i),unpack([lt(0,d),imp(eq(i,0),eq(u,0)),imp(lt(0,i),Form(i,u,d))],old,have(Local(i,u,d,x,y),stepRule,cases(Inv(s(i),x,y),eq(i,0),zeroStep,have(lt(0,i),strict(0,i,zero(i),intro(mp(eq(i,0),'hyp',sym()))),positiveStep)))))))));
const premises=[E(A,B,0,0),E(C,D,0,1),Rule(n,A,B,C,D)];
lemma('inverse_triangle_induct',[n,A,B,C,D],premises,all(i,At(i)),induct(i,start,step));
lemma('inverse_triangle_invariant',[n,A,B,C,D,x,y],[...premises,E(A,B,n,x),E(C,D,n,y)],Inv(n,x,y),invoke([a,b],[le(n,n),E(A,B,n,a),E(C,D,n,b)],Inv(n,a,b),[x,y],[refl(n),'hyp','hyp'],spec(i,At(i),n,apply('inverse_triangle_induct',[n,A,B,C,D]))));
// Explicit existential PA trace totality, using two β-code appends per step.
const Trace=n=>{const [A,B,C,D]=vars('uc us dc ds');return exists([A,B,C,D],conj(E(A,B,0,0),E(C,D,0,1),Rule(n,A,B,C,D)))};
const oldLast=(j,xx,yy)=>invoke([a,b,c,e,t],[lt(a,i),E(A,B,a,b),E(C,D,a,c),E(A,B,s(a),e),E(C,D,s(a),t)],Local(a,b,c,e,t),[j,xx,yy,x,y]);
const baseTrace=appendCode(0,0,0,0,A,B,appendCode(0,0,0,1,C,D,witnesses([A,B,C,D],pack('hyp','hyp',gens([j,u,d,x,y],intros(5,absurd(conflict(j,0,'hyp',zero(j)))))))));
const ruleExtend=(newU,newD)=>{
 const currentEqU=have(eq(j,i),'hyp',sameEntry(U,V,i,u,a,change(z=>E(U,V,z,u),j,i,'hyp','hyp'),copyEntry(A,B,U,V,s(i),i,a,refl(s(i)),'hyp')));
 const currentEqD=have(eq(j,i),'hyp',sameEntry(W,Z,i,d,b,change(z=>E(W,Z,z,d),j,i,'hyp','hyp'),copyEntry(C,D,W,Z,s(i),i,b,refl(s(i)),'hyp')));
 const nextEqU=sameEntry(U,V,s(i),x,newU,change(z=>E(U,V,s(z),x),j,i,'hyp','hyp'),'hyp');
 const nextEqD=sameEntry(W,Z,s(i),y,newD,change(z=>E(W,Z,s(z),y),j,i,'hyp','hyp'),'hyp');
 const localLast=change(z=>Local(z,u,d,x,y),i,j,sym(),change(z=>Local(i,z,d,x,y),a,u,sym(currentEqU),change(z=>Local(i,a,z,x,y),b,d,sym(currentEqD),change(z=>Local(i,a,b,z,y),newU,x,sym(nextEqU),change(z=>Local(i,a,b,newU,z),newD,y,sym(nextEqD),(newU===a?both(intro(both('ring','ring')),intro(absurd(conflict(0,0,change(z=>lt(0,z),i,0,'hyp','hyp'),refl(0))))):both(intro(absurd(conflict(0,0,change(z=>lt(0,z),i,0,'hyp','hyp'),refl(0)))),intro(both('ring','ring')))))))));
 const earlier=have(lt(j,i),strict(j,i,unsucc(j,i),'hyp'),obtain(c,E(A,B,j,c),readEntry(A,B,j),obtain(e,E(C,D,j,e),readEntry(C,D,j),obtain(t,E(A,B,s(j),t),readEntry(A,B,s(j)),obtain(vx,E(C,D,s(j),vx),readEntry(C,D,s(j)),
  have(eq(c,u),sameEntry(U,V,j,c,u,copyEntry(A,B,U,V,s(i),j,c,ltLe(j,i,s(i),'hyp',use('le_succ',i)),'hyp'),'hyp'),
  have(eq(e,d),sameEntry(W,Z,j,e,d,copyEntry(C,D,W,Z,s(i),j,e,ltLe(j,i,s(i),'hyp',use('le_succ',i)),'hyp'),'hyp'),
  have(eq(t,x),sameEntry(U,V,s(j),t,x,copyEntry(A,B,U,V,s(i),s(j),t,succBound(j,i),'hyp'),'hyp'),
  have(eq(vx,y),sameEntry(W,Z,s(j),vx,y,copyEntry(C,D,W,Z,s(i),s(j),vx,succBound(j,i),'hyp'),'hyp'),
  change(z=>Local(j,z,d,x,y),c,u,'hyp',change(z=>Local(j,c,z,x,y),e,d,'hyp',change(z=>Local(j,c,e,z,y),t,x,'hyp',change(z=>Local(j,c,e,t,z),vx,y,'hyp',oldLocal(j,c,e,t,vx))))))))))))));
 return gens([j,u,d,x,y],intros(5,cases(Local(j,u,d,x,y),eq(j,i),localLast,earlier)));
};
const vx=v('old denominator next');
const succBound=(j,i)=>mp(lt(j,i),use('succ_le_succ',s(j),i),'hyp');
const oldLocal=(j,a0,b0,x0,y0)=>{const [j0,a1,b1,x1,y1]=vars('rj ru rd rx ry');return invoke([j0,a1,b1,x1,y1],[lt(j0,i),E(A,B,j0,a1),E(C,D,j0,b1),E(A,B,s(j0),x1),E(C,D,s(j0),y1)],Local(j0,a1,b1,x1,y1),[j,a0,b0,x0,y0]);};
const appendStep=(newU,newD)=>appendCode(A,B,s(i),newU,U,V,appendCode(C,D,s(i),newD,W,Z,witnesses([U,V,W,Z],pack(copyEntry(A,B,U,V,s(i),0,0,posSucc(i),'hyp'),copyEntry(C,D,W,Z,s(i),0,1,posSucc(i),'hyp'),ruleExtend(newU,newD)))));
const totalStep=obtainAll([A,B,C,D],conj(E(A,B,0,0),E(C,D,0,1),Rule(i,A,B,C,D)),'hyp',unpack([E(A,B,0,0),E(C,D,0,1),Rule(i,A,B,C,D)],'hyp',obtain(a,E(A,B,i,a),readEntry(A,B,i),obtain(b,E(C,D,i,b),readEntry(C,D,i),cases(Trace(s(i)),eq(i,0),appendStep(a,b),have(lt(0,i),strict(0,i,zero(i),intro(mp(eq(i,0),'hyp',sym()))),appendStep(nextU(i,a,b),nextD(i,b))))))));
lemma('inverse_triangle_trace_total',[],[],all(i,Trace(i)),induct(i,baseTrace,totalStep));
const whole=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
const ids=['inverse_triangle_trace_total','inverse_triangle_invariant','beta_append'];
lemma('scope_inverse_triangle_bundle',[],[],conj(...ids.map(whole)),pack(...ids.map(x=>use(x))));
const proof=request('scope_inverse_triangle_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,4).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/inverse-triangle168/receipt');console.log('retained',installReplayArtifacts(r,'.work/inverse-triangle168/receipt'));console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}}finally{await worker.close()}
