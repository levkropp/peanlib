import '../tools/proofs.mjs';
import {vars,add,mul,s,eq,lt,le,lemma,request} from '../tools/calculus.mjs';
import {sub as S} from '../tools/graphs.mjs';
import {json,sha,line} from '../tools/environment.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import {resolve,join} from 'node:path';import {mkdirSync} from 'node:fs';
const [a,b,c]=vars('a b c');
lemma('funiter_add_comm',[a,b],[],eq(add(a,b),add(b,a)),'ring');
lemma('funiter_add_succ',[a,b],[],eq(add(a,s(b)),s(add(a,b))),'ring');
lemma('funiter_mul_succ',[a,b],[],eq(mul(a,s(b)),add(mul(a,b),a)),'ring');
lemma('funiter_mul_comm',[a,b],[],eq(mul(a,b),mul(b,a)),'ring');
lemma('funiter_add_assoc',[a,b,c],[],eq(add(add(a,b),c),add(a,add(b,c))),'ring');
lemma('funiter_add_zero',[a],[],eq(add(a,0),a),'ring');
lemma('funiter_mul_zero',[a],[],eq(mul(a,0),0),'ring');
const known=new Set(json('pa.json').map(r=>r[0])),custom=new Map(),forms=[],proofs=[];
for(const n of ['funiter_add_comm','funiter_add_succ','funiter_mul_succ','funiter_mul_comm','funiter_add_assoc','funiter_add_zero','funiter_mul_zero']){const req=request(n);forms.push(req[1]);if(req[2][0]==='library'){for(const row of req[2][1])if(!known.has(row[0]))custom.set(row[0],row);proofs.push(req[2][2])}else proofs.push(req[2])}
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...custom.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='funiter_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'));
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
