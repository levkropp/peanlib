import fs from 'node:fs';
let pre=fs.readFileSync('.work/lucas-alpha-cast158/alpha.mjs','utf8').split("const proof=request('scope_alpha_natural_trace')")[0];
pre=pre.replace('pack,both,left','pack,both,cases,left').replace('ltLe,change,posSucc','ltLe,change,posSucc,strict,unsucc,succLe');
pre=pre.replace('const goal=k=>every([z,a,b,x,y],','const goal=k=>{const [z,a,b,x,y]=vars("gz ga gb gx gy");return every([z,a,b,x,y],').replace('inv(z,a,b,x,y)));\nconst doStep','inv(z,a,b,x,y)))};\nconst doStep');
pre+="import {appendCode,copyEntry} from '../../tools/append.mjs';import {readBack} from '../../tools/tabulate.mjs';import {readPower} from '../../tools/recursion.mjs';\n";
const add=String.raw`
const [A1,B1,C1,D1,aa,bb,xx,yy]=vars('A1 B1 C1 D1 aa bb xx yy');
const pieces=(A,B,C,D,n,a,b)=>[E(A,B,0,1),E(C,D,0,0),rule(A,B,C,D,n),E(A,B,n,a),E(C,D,n,b)];
const Trace=(n,a,b)=>exists([A,B,C,D],conj(...pieces(A,B,C,D,n,a,b)));
const allTrace=n=>exists([a,b],Trace(n,a,b));
const start1=both(witness(0,'ring'),witness(0,'ring')),start0=both(witness(1,'ring'),witness(0,'ring'));
const baseRule=gens([i,aa,bb,xx,yy],intros(5,absurd(conflict(i,0,'hyp',zero(i)))));
const baseTotal=witnesses([1,0,1,1,0,1],pack(start1,start0,baseRule,start1,start0));
const na=mul(3,b),nb=a;
const prevRuleTotal=doStep(n,i,aa,bb,xx,yy,'hyp',readBack(A,B,A1,B1,s(n),i,aa,'hyp',ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp'),readBack(C,D,C1,D1,s(n),i,bb,'hyp',ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp'),readBack(A,B,A1,B1,s(n),s(i),xx,'hyp',succLe(s(i),n,'hyp'),'hyp'),readBack(C,D,C1,D1,s(n),s(i),yy,'hyp',succLe(s(i),n,'hyp'),'hyp'));
const oldTotal=have(lt(i,n),strict(i,n,unsucc(i,n,'hyp'),'hyp'),prevRuleTotal);
const here=(a,b,c,d,value,actual)=>sameEntry(c,d,i,actual,value,'hyp',change(k=>E(c,d,k,value),n,i,sym(),copyEntry(a,b,c,d,s(n),n,value,refl(s(n)))));
const nxt=(c,d,value,actual)=>sameEntry(c,d,s(i),actual,value,'hyp',change(k=>E(c,d,s(k),value),n,i,sym(),'hyp'));
const eqs=[here(A,B,A1,B1,a,aa),here(C,D,C1,D1,b,bb),nxt(A1,B1,na,xx),nxt(C1,D1,nb,yy)];
const vals=[a,b,na,nb], actual=[aa,bb,xx,yy];let now=both('ring','ring');
for(let j=0;j<4;j++){const ts=vals.map((v,k)=>k<j?actual[k]:v);now=change(k=>step(...ts.map((v,i)=>i===j?k:v)),vals[j],actual[j],sym(eqs[j]),now)}
const extRule=gens([i,aa,bb,xx,yy],intros(5,cases(step(aa,bb,xx,yy),eq(i,n),now,oldTotal)));
const append=obtainAll([A,B,C,D],conj(...pieces(A,B,C,D,n,a,b)),'hyp',unpack(pieces(A,B,C,D,n,a,b),'hyp',appendCode(A,B,s(n),na,A1,B1,appendCode(C,D,s(n),nb,C1,D1,witnesses([A1,B1,C1,D1],pack(copyEntry(A,B,A1,B1,s(n),0,1,posSucc(n)),copyEntry(C,D,C1,D1,s(n),0,0,posSucc(n)),extRule,'hyp','hyp'))))));
lemma('scope_alpha_append',[n,a,b],[Trace(n,a,b)],Trace(s(n),na,nb),append);
const nextTotal=obtainAll([a,b],Trace(n,a,b),'hyp',witnesses([na,nb],apply('scope_alpha_append',[n,a,b])));
lemma('scope_alpha_total',[],[],all(n,allTrace(n)),induct(n,baseTotal,nextTotal));
const [rr,ss,tt,uu,j0,zz]=vars('rr ss tt uu j0 zz');
const per=invoke([Z,U,V,X,Y],[P(3,k,Z),rule(A,B,C,D,O(k)),E(A,B,T(k),U),E(C,D,T(k),V),E(A,B,O(k),X),E(C,D,O(k),Y)],inv(Z,U,V,X,Y),[z,r,t,a,b],['hyp','hyp','hyp','hyp','hyp','hyp'],spec(j0,goal(j0),k,apply('scope_alpha_natural_trace',[A,B,C,D],['hyp','hyp'])));
const target=exists([z],and(P(3,k,z),Trace(O(k),0,z)));
const produce=readPower(3,k,z,obtainAll([a,b],Trace(O(k),a,b),spec(j0,allTrace(j0),O(k),use('scope_alpha_total')),obtainAll([A,B,C,D],conj(...pieces(A,B,C,D,O(k),a,b)),'hyp',unpack(pieces(A,B,C,D,O(k),a,b),'hyp',obtain(r,E(A,B,T(k),r),readEntry(A,B,T(k)),obtain(t,E(C,D,T(k),t),readEntry(C,D,T(k)),unpack([eq(r,z),eq(t,0),eq(a,0),eq(b,z)],per,witness(z,both('hyp',witnesses([A,B,C,D],pack('hyp','hyp','hyp',change(v=>E(A,B,O(k),v),a,0,'hyp','hyp'),change(v=>E(C,D,O(k),v),b,z,'hyp','hyp'))))))))))));
lemma('scope_alpha_total_odd',[k],[],target,produce);
const proof=request('scope_alpha_total_odd'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);const worker=prover([]);try{if(process.env.TRIAL){let t=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(t.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,4).map(({reason,path,goal})=>({reason,path,goal}))}))));process.exitCode=t.results.every(r=>r.ok)?0:1}else{const R=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!R.ok){console.log(R.trial?.issues?.slice(0,4));process.exitCode=1}else{saveResult(R,'.work/lucas-alpha-cast158/alpha-total');console.log('checked',R.evidence.sha256.task)}}}finally{await worker.close()}
`;
fs.writeFileSync('.work/lucas-alpha-cast158/alpha-total.mjs',pre+add);
