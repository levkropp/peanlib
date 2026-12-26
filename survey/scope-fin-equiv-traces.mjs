import {sha,line,json} from '../tools/environment.mjs';
import {linearScript} from '../tools/linear-search.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import{join,resolve}from'node:path';
import{mkdirSync}from'node:fs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],s=x=>['s',x],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],eq=(a,b)=>['=',a,b];
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g};
const forms=[],proofs=[];
function linear(name,n,hs,g){const f=wrap(n,hs,g),p=linearScript(f);if(!p.proof)throw Error(name+': '+JSON.stringify(p));forms.push(f);proofs.push(p.proof)}
linear('left fin injection bound',3,[lt(v(0),v(2))],lt(v(0),add(v(2),v(1)))); // m n k
linear('right fin injection bound',3,[lt(v(0),v(1))],lt(add(v(2),v(0)),add(v(2),v(1))));
linear('right index lower bound',2,[],le(v(1),add(v(1),v(0)))); // m k
linear('difference bound',4,[eq(add(v(3),v(0)),v(1)),lt(v(1),add(v(3),v(2)))],lt(v(0),v(2))); // m n k d
linear('difference unique',3,[eq(add(v(2),v(1)),add(v(2),v(0)))],eq(v(1),v(0))); // m d k
linear('upper predecessor bound',2,[lt(v(0),s(v(1)))],le(v(0),v(1))); // n k
linear('upper singleton unique',2,[lt(v(0),s(v(1))),le(v(1),v(0))],eq(v(0),v(1)));
linear('positive successor bound',2,[lt(v(0),v(1))],lt(s(v(0)),s(v(1))));
linear('successor strict',1,[],lt(v(0),s(v(0))));
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=proofs.reduceRight((r,l)=>['both',l,r]),task=['pa',ast,'?'],id='finequiv_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'))
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
