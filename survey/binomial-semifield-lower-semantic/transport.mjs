import fs from 'node:fs';
import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,absurd,cases,request,entries} from '../../tools/calculus.mjs';
import {choose as B,factorial as F,power as P,descFactorial as Desc,sub as Sub} from '../../tools/graphs.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const mode=process.argv[2]||'upper',oldName=({upper:'nat_desc_factorial_le_pow',strict:'desc_factorial_strict',lower:'nat_pow_sub_le_desc_factorial'})[mode];
const old=JSON.parse(fs.readFileSync('tasks/'+oldName+'.json','utf8'))[1],formula=entries.get(oldName).formula;
if(JSON.stringify(old)!==JSON.stringify(formula))throw Error('canonical arithmetic theorem formula mismatch '+oldName);
const [n,k,c,f,p,r,N,K,D0,P0,R0]=vars('row length choose factorial power base oldrow oldlen olddesc oldpow oldbase');
const fd=mul(f,c),graph=witnesses([f,c],pack('hyp','hyp','rfl'));
const bound={upper:every([n,k,c,f,p],impl(B(n,k,c),F(k,f),P(n,k,p),le(fd,p))),
 strict:every([n,k,c,f,p],impl(neg(eq(n,0)),le(2,k),B(n,k,c),F(k,f),P(n,k,p),lt(fd,p))),
 lower:every([n,k,r,c,f,p],impl(Sub(add(n,1),k,r),B(n,k,c),F(k,f),P(r,k,p),le(p,fd)))}[mode];
const transport={upper:gens([n,k,c,f,p],intros(3,invoke([N,K,D0,P0],[Desc(N,K,D0),P(N,K,P0)],le(D0,P0),[n,k,fd,p],[graph,'hyp'],'hyp'))),
 strict:gens([n,k,c,f,p],intros(5,invoke([N,K,D0,P0],[lt(0,N),le(2,K),Desc(N,K,D0),P(N,K,P0)],lt(D0,P0),[n,k,fd,p],[pos(n),'hyp',graph,'hyp'],'hyp'))),
 lower:gens([n,k,r,c,f,p],intros(4,invoke([N,K,R0,P0,D0],[Sub(add(N,1),K,R0),P(R0,K,P0),Desc(N,K,D0)],le(P0,D0),[n,k,r,p,fd],['hyp','hyp',graph],'hyp')))}[mode];
const e=entries.get('beta_append'),append=every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal));
lemma('scope_choose_semifield_transport',[],[old],and(append,bound),both(use('beta_append'),transport));
const proof=request('scope_choose_semifield_transport'),task=['pa',proof[1],'?'];console.log(mode,oldName,'candidate bytes',JSON.stringify(proof).length);
const worker=prover([]);try {const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial?.issues?.map(i=>({reason:i.reason,path:i.path}))??r.trial));process.exitCode=1}else{saveResult(r,'.work/nat-choose-semi139/'+mode+'-pa');console.log('checked',r.evidence.sha256.task)}}finally{await worker.close()}

