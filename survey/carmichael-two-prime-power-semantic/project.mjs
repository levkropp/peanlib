import fs from 'node:fs';
import {vars,v,add,mul,eq,lt,le,neg,imp,impl,and,all,every,lemma,left,right,request,lower} from '../../tools/calculus.mjs';
import {power as P,coprime as C,modEq as M} from '../../tools/graphs.mjs';
import {divides as D} from '../../tools/sequence.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [A,X,Y]=vars('A X Y');
const Per=(n,k)=>{let [a,x]=vars('base value');return every([a,x],impl(C(n,a),P(a,k,x),M(n,x,1)))};
const Cand=(n,k)=>and(lt(0,k),Per(n,k));
const least=(n,k)=>{let j=v('other');return and(Cand(n,k),all(j,imp(Cand(n,j),le(k,j))))};
const leastDiv=every([A,X,Y],impl(least(A,X),Per(A,Y),D(X,Y)));
const H=JSON.parse(fs.readFileSync('survey/carmichael-dvd-totient-semantic/full-target.json','utf8'));
if(JSON.stringify(lower(leastDiv))!==JSON.stringify(H[2][2][2]))throw Error('prior least period formula mismatch');
lemma('scope_carmichael_least_projection',[],[H],leastDiv,right(H[2][2][1],right(H[2][1],right(H[1],'hyp'))));
const proof=request('scope_carmichael_least_projection'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);
const worker=prover([]);try{const t=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!t.ok){console.log(JSON.stringify(t.trial?.issues?.slice(0,5).map(({reason,path,goal})=>({reason,path,goal}))??t.trial));process.exitCode=1}else{saveResult(t,'.work/nat-carmichael-two143/project');console.log('checked',t.evidence.sha256.task)}}finally{await worker.close()}
