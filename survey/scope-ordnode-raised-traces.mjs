import '../tools/proofs.mjs';
import {request} from '../tools/calculus.mjs';
import {sha,line,json} from '../tools/environment.mjs';
import {linearScript} from '../tools/linear-search.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import{join,resolve}from'node:path';import{mkdirSync}from'node:fs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],mul=(x,y)=>['*',x,y],s=x=>['s',x],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],eq=(a,b)=>['=',a,b];
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g};
const forms=[],proofs=[];
function linear(name,n,hs,g){const f=wrap(n,hs,g),p=linearScript(f);if(!p.proof)throw Error(name+': '+JSON.stringify(p));forms.push(f);proofs.push(p.proof)}
linear('raised same lower',1,[],le(v(0),v(0)));
linear('raised successor lower',1,[],le(v(0),s(v(0))));
linear('raised strict bounded alternative',2,[lt(v(1),v(0)),le(v(0),s(v(1)))],eq(v(0),s(v(1))));
linear('raise left translation',3,[eq(v(0),s(v(1)))],eq(add(v(2),v(0)),s(add(v(2),v(1)))));
linear('raise right translation',3,[eq(v(0),s(v(1)))],eq(add(v(0),v(2)),s(add(v(1),v(2)))));
linear('lower bound to next',2,[le(v(1),v(0))],le(v(1),s(v(0))));
const req=request('distance_bound'),known=new Set(json('pa.json').map(r=>r[0])),custom=req[2][0]==='library'?req[2][1].filter(r=>!known.has(r[0])):[];forms.push(req[1]);proofs.push(req[2][0]==='library'?req[2][2]:req[2]);
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',custom,proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='ordnode_raised_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'))
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
