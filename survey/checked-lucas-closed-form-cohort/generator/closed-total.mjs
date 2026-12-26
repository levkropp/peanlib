import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,imp,impl,and,conj,all,every,ex,exists,gens,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,cases,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,conflict,ltLe,change,strict,unsucc,succLe,posSucc} from '../../tools/order.mjs';
import {entry as E} from '../../tools/sequence.mjs';
import {readEntry,sameEntry} from '../../tools/entry.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [n,i,j,a,b,z,x,y,w,A,B,C,D,G,H,r,t,u,p,q,k]=vars('n i j a b z x y w A B C D G H r t u p q k');
const sq=a=>mul(a,a);
const U=(a,b)=>add(sq(a),mul(3,sq(b))),V=(a,b)=>mul(2,mul(a,b));
const norm=(a,b)=>eq(sq(a),add(1,mul(3,sq(b))));
const link=(a,z)=>eq(z,mul(2,a));
const step=(a,b,z,x,y,w)=>conj(eq(x,U(a,b)),eq(y,V(a,b)),eq(add(w,2),sq(z)));
const inv=(a,b,z)=>and(norm(a,b),link(a,z));
const nextNorm=via(sq(U(a,b)),congr(k,sq(k),x,U(a,b),'hyp'),sq(add(add(1,mul(3,sq(b))),mul(3,sq(b)))),congr(k,sq(add(k,mul(3,sq(b)))),sq(a),add(1,mul(3,sq(b))),'hyp'),
add(1,mul(4,mul(add(1,mul(3,sq(b))),mul(3,sq(b))))),'ring',
add(1,mul(4,mul(sq(a),mul(3,sq(b))))),congr(k,add(1,mul(4,mul(k,mul(3,sq(b))))),add(1,mul(3,sq(b))),sq(a),sym()),
add(1,mul(3,sq(V(a,b)))),'ring',congr(k,add(1,mul(3,sq(k))),V(a,b),y,sym()));
const sumEq=via(sq(z),'hyp',sq(mul(2,a)),congr(k,sq(k),z,mul(2,a),'hyp'),add(add(mul(2,sq(a)),mul(2,sq(a))),0),'ring',add(add(mul(2,sq(a)),mul(2,add(1,mul(3,sq(b))))),0),congr(k,add(add(mul(2,sq(a)),mul(2,k)),0),sq(a),add(1,mul(3,sq(b))),'hyp'),add(mul(2,U(a,b)),2),'ring',congr(k,add(mul(2,k),2),U(a,b),x,sym()));
const nextLink=['mp',eq(add(w,2),add(mul(2,x),2)),use('add_right_cancel',w,mul(2,x),2),sumEq];
lemma('scope_ll_closed_step',[a,b,z,x,y,w],[inv(a,b,z),step(a,b,z,x,y,w)],inv(x,y,w),unpack([norm(a,b),link(a,z)],'hyp',unpack([eq(x,U(a,b)),eq(y,V(a,b)),eq(add(w,2),sq(z))],'hyp',both(nextNorm,nextLink))));
const rule=(A,B,C,D,G,H,n)=>{const [i,a,b,z,x,y,w]=vars('i a b z x y w');return every([i,a,b,z,x,y,w],impl(lt(i,n),E(A,B,i,a),E(C,D,i,b),E(G,H,i,z),E(A,B,s(i),x),E(C,D,s(i),y),E(G,H,s(i),w),step(a,b,z,x,y,w)))};
const initial=[E(A,B,0,2),E(C,D,0,1),E(G,H,0,4)];
const goal=n=>every([a,b,z],impl(E(A,B,n,a),E(C,D,n,b),E(G,H,n,z),inv(a,b,z)));
const base=gens([a,b,z],intros(3,have(eq(a,2),sameEntry(A,B,0,a,2),have(eq(b,1),sameEntry(C,D,0,b,1),have(eq(z,4),sameEntry(G,H,0,z,4),change(k=>inv(k,b,z),2,a,sym(),change(k=>inv(2,k,z),1,b,sym(),change(k=>inv(2,1,k),4,z,sym(),both('ring','ring')))))))));
const old=invoke([a,b,z],[E(A,B,n,a),E(C,D,n,b),E(G,H,n,z)],inv(a,b,z),[r,t,u]);
const [I,AA,BB,ZZ,XX,YY,WW]=vars("I AA BB ZZ XX YY WW");const now=invoke([I,AA,BB,ZZ,XX,YY,WW],[lt(I,s(n)),E(A,B,I,AA),E(C,D,I,BB),E(G,H,I,ZZ),E(A,B,s(I),XX),E(C,D,s(I),YY),E(G,H,s(I),WW)],step(AA,BB,ZZ,XX,YY,WW),[n,r,t,u,x,y,w],[refl(s(n)),'hyp','hyp','hyp','hyp','hyp','hyp']);
const advance=gens([x,y,w],intros(3,obtain(r,E(A,B,n,r),readEntry(A,B,n),obtain(t,E(C,D,n,t),readEntry(C,D,n),obtain(u,E(G,H,n,u),readEntry(G,H,n),apply('scope_ll_closed_step',[r,t,u,x,y,w],[old,now]))))));
const genGoal=n=>imp(rule(A,B,C,D,G,H,n),goal(n));
const gb=intros(1,base);
const ga=intros(1,have(rule(A,B,C,D,G,H,n),gens([i,a,b,z,x,y,w],intros(7,invoke([j,r,t,u,p,q,k],[lt(j,s(n)),E(A,B,j,r),E(C,D,j,t),E(G,H,j,u),E(A,B,s(j),p),E(C,D,s(j),q),E(G,H,s(j),k)],step(r,t,u,p,q,k),[i,a,b,z,x,y,w],[ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp','hyp','hyp','hyp','hyp','hyp']))),have(goal(n),['mp',rule(A,B,C,D,G,H,n),'hyp','hyp'],advance)));
lemma('scope_ll_closed_trace',[A,B,C,D,G,H],initial,all(n,genGoal(n)),induct(n,gb,ga));
import {appendCode,copyEntry} from '../../tools/append.mjs';import {readBack} from '../../tools/tabulate.mjs';

const [A1,B1,C1,D1,G1,H1]=vars('A1 B1 C1 D1 G1 H1');
const [ri,ra,rb,rz,rx,ry,rw]=vars('ri ra rb rz rx ry rw');
const codes=[A,B,C,D,G,H],newcodes=[A1,B1,C1,D1,G1,H1];
const pieces=(A,B,C,D,G,H,n,a,b,z)=>[E(A,B,0,2),E(C,D,0,1),E(G,H,0,4),rule(A,B,C,D,G,H,n),E(A,B,n,a),E(C,D,n,b),E(G,H,n,z),inv(a,b,z)];
const trace=(n)=>exists([...codes,a,b,z],conj(...pieces(...codes,n,a,b,z)));
const invN=(a,b,z)=>and(norm(a,b),link(a,z));
const nextA=U(a,b),nextB=V(a,b),nextZ=mul(2,nextA);
const nextSum=via(add(add(mul(2,sq(a)),mul(2,add(1,mul(3,sq(b))))),0),'ring',add(add(mul(2,sq(a)),mul(2,sq(a))),0),congr(k,add(add(mul(2,sq(a)),mul(2,k)),0),add(1,mul(3,sq(b))),sq(a),sym()),sq(mul(2,a)),'ring',congr(k,sq(k),mul(2,a),z,sym()));
lemma('scope_ll_closed_choose_next',[a,b,z],[inv(a,b,z)],step(a,b,z,nextA,nextB,nextZ),unpack([norm(a,b),link(a,z)],'hyp',pack('ring','ring',via(add(add(mul(2,sq(a)),mul(2,add(1,mul(3,sq(b))))),0),'ring',nextSum))));
const init=both(witness(0,'ring'),witness(0,'ring'));
const baseRule=gens([i,ra,rb,rz,rx,ry,rw],intros(7,absurd(conflict(i,0,'hyp',zero(i)))));
const start=witnesses([2,2,1,1,4,4,2,1,4],pack(init,init,init,baseRule,init,init,init,both('ring','ring')));
const oldRule=invoke([I,AA,BB,ZZ,XX,YY,WW],[lt(I,n),E(A,B,I,AA),E(C,D,I,BB),E(G,H,I,ZZ),E(A,B,s(I),XX),E(C,D,s(I),YY),E(G,H,s(I),WW)],step(AA,BB,ZZ,XX,YY,WW),[i,ra,rb,rz,rx,ry,rw],[ 'hyp',readBack(A,B,A1,B1,s(n),i,ra,'hyp',ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp'),readBack(C,D,C1,D1,s(n),i,rb,'hyp',ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp'),readBack(G,H,G1,H1,s(n),i,rz,'hyp',ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp'),readBack(A,B,A1,B1,s(n),s(i),rx,'hyp',succLe(s(i),n,'hyp'),'hyp'),readBack(C,D,C1,D1,s(n),s(i),ry,'hyp',succLe(s(i),n,'hyp'),'hyp'),readBack(G,H,G1,H1,s(n),s(i),rw,'hyp',succLe(s(i),n,'hyp'),'hyp')]);
const oldCase=have(lt(i,n),strict(i,n,unsucc(i,n,'hyp'),'hyp'),oldRule);
const here=(a,b,c,d,value,actual)=>sameEntry(c,d,i,actual,value,'hyp',change(k=>E(c,d,k,value),n,i,sym(),copyEntry(a,b,c,d,s(n),n,value,refl(s(n)))));
const nxt=(c,d,value,actual)=>sameEntry(c,d,s(i),actual,value,'hyp',change(k=>E(c,d,s(k),value),n,i,sym(),'hyp'));
let newCase=apply('scope_ll_closed_choose_next',[a,b,z]);
let values=[a,b,z,nextA,nextB,nextZ],actuals=[ra,rb,rz,rx,ry,rw];
let eqs=[here(A,B,A1,B1,a,ra),here(C,D,C1,D1,b,rb),here(G,H,G1,H1,z,rz),nxt(A1,B1,nextA,rx),nxt(C1,D1,nextB,ry),nxt(G1,H1,nextZ,rw)];
for(let j=0;j<6;j++){const vals=values.map((v,k)=>k<j?actuals[k]:v);newCase=change(k=>step(...vals.map((v,i)=>i===j?k:v)),values[j],actuals[j],sym(eqs[j]),newCase)}
const extendRule=gens([i,ra,rb,rz,rx,ry,rw],intros(7,cases(step(ra,rb,rz,rx,ry,rw),eq(i,n),newCase,oldCase)));
const first=(a,b,c,d,u)=>copyEntry(a,b,c,d,s(n),0,u,posSucc(n));
const newInv=apply('scope_ll_closed_step',[a,b,z,nextA,nextB,nextZ],['hyp',apply('scope_ll_closed_choose_next',[a,b,z])]);
const body=witnesses([...newcodes,nextA,nextB,nextZ],pack(first(A,B,A1,B1,2),first(C,D,C1,D1,1),first(G,H,G1,H1,4),extendRule,'hyp','hyp','hyp',newInv));
const advanceTotal=obtainAll([...codes,a,b,z],conj(...pieces(...codes,n,a,b,z)),'hyp',unpack(pieces(...codes,n,a,b,z),'hyp',appendCode(A,B,s(n),nextA,A1,B1,appendCode(C,D,s(n),nextB,C1,D1,appendCode(G,H,s(n),nextZ,G1,H1,body)))));
lemma('scope_ll_closed_total',[],[],all(n,trace(n)),induct(n,start,advanceTotal));
const proof=request('scope_ll_closed_total'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);const worker=prover([]);try{if(process.env.TRIAL){let t=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(t.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,4).map(({reason,path,goal})=>({reason,path,goal}))}))));process.exitCode=t.results.every(r=>r.ok)?0:1}else{const R=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!R.ok){console.log(R.trial?.issues?.slice(0,4));process.exitCode=1}else{saveResult(R,'.work/lucas-closed-form157/total');console.log('checked',R.evidence.sha256.task)}}}finally{await worker.close()}
