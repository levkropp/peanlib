import fs from 'node:fs';
const p='.work/lucas-closed-form157/closed-trace.mjs';
let pre=fs.readFileSync(p,'utf8').split("const proof=request('scope_ll_closed_trace')")[0];
pre=pre.replace('unpack,obtain,obtainAll,via','unpack,obtain,obtainAll,witness,witnesses,cases,via').replace('conflict,ltLe,change','conflict,ltLe,change,strict,unsucc,succLe,posSucc');
pre+="import {appendCode,copyEntry} from '../../tools/append.mjs';import {readBack} from '../../tools/tabulate.mjs';\n";
const add=String.raw`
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
`;
fs.writeFileSync('.work/lucas-closed-form157/closed-total.mjs',pre+add);
