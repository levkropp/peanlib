import {json,sha,line} from '../tools/environment.mjs';
import {linearScript} from '../tools/linear-search.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import{join,resolve}from'node:path';
import{mkdirSync}from'node:fs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],s=x=>['s',x],lt=(a,b)=>['lt',a,b],eq=(a,b)=>['=',a,b];
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g};
const forms=[],proofs=[];
function linear(name,n,hs,g){const f=wrap(n,hs,g),p=linearScript(f);if(!p.proof)throw Error(name+': '+JSON.stringify(p));forms.push(f);proofs.push(p.proof)}
linear('zero bound',1,[],lt(0,s(v(0))));
linear('successor bound',2,[lt(v(0),v(1))],lt(s(v(0)),s(v(1))));
linear('predecessor bound',2,[lt(s(v(0)),s(v(1)))],lt(v(0),v(1)));
linear('left complement step',3,[eq(s(add(v(1),v(0))),v(2))],eq(s(add(s(v(1)),v(0))),s(v(2))));
linear('right complement step',3,[eq(s(add(v(1),v(0))),v(2))],eq(s(add(v(1),s(v(0)))),s(v(2))));
linear('complement uniqueness',4,[eq(s(add(v(2),v(1))),v(3)),eq(s(add(v(2),v(0))),v(3))],eq(v(1),v(0)));
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=proofs.reduceRight((r,l)=>['both',l,r]),task=['pa',ast,'?'],id='fin2_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
