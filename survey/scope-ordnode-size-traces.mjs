import {sha,line,json} from '../tools/environment.mjs';
import {linearScript} from '../tools/linear-search.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import{join,resolve}from'node:path';import{mkdirSync}from'node:fs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],mul=(x,y)=>['*',x,y],s=x=>['s',x],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],eq=(a,b)=>['=',a,b];
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g};
const forms=[],proofs=[];
function linear(name,n,hs,g){const f=wrap(n,hs,g),p=linearScript(f);if(!p.proof)throw Error(name+': '+JSON.stringify(p));forms.push(f);proofs.push(p.proof)}
linear('cached node size positive',2,[],lt(0,s(add(v(1),v(0)))));
linear('zero balance impossible',1,[le(1,v(0)),le(v(0),mul(3,0))],'bot');
linear('two oversized subtrees impossible',2,[lt(mul(3,v(1)),v(0)),lt(mul(3,v(0)),v(1))],'bot');
linear('up small to large',3,[le(v(1),v(0)),le(add(v(2),v(1)),1),lt(1,add(v(2),v(0)))],le(v(2),mul(3,v(0))));
linear('up ratio monotonic',3,[le(v(1),v(0)),le(v(2),mul(3,v(1)))],le(v(2),mul(3,v(0))));
linear('down small monotonic',3,[le(v(1),v(0)),le(add(v(2),v(0)),1)],le(add(v(2),v(1)),1));
linear('down ratio monotonic',3,[le(v(1),v(0)),le(v(0),mul(3,v(2)))],le(v(1),mul(3,v(2))));
linear('zero small',1,[le(add(v(0),0),1)],le(v(0),1));
linear('zero large',1,[le(v(0),mul(3,0))],le(v(0),1));
linear('zero balance reverse',1,[le(v(0),1)],le(add(v(0),0),1));
linear('sum child symmetry',2,[],eq(add(v(1),v(0)),add(v(0),v(1))));
linear('cached size graph transport',5,[eq(v(4),s(add(v(3),v(2)))),eq(v(3),v(1)),eq(v(2),v(0))],eq(v(4),s(add(v(1),v(0)))));
linear('left rotation size',3,[],eq(s(add(s(add(v(2),v(1))),v(0))),add(add(add(v(2),v(1)),v(0)),2)));
linear('right rotation size',3,[],eq(s(add(v(2),s(add(v(1),v(0))))),add(add(add(v(2),v(1)),v(0)),2)));
linear('double rotation middle cached size',5,[eq(v(2),s(add(v(1),v(0))))],eq(s(add(s(add(v(4),v(1))),s(add(v(0),v(3))))),add(add(add(v(4),v(2)),v(3)),2)));
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=proofs.reduceRight((r,l)=>['both',l,r]),task=['pa',ast,'?'],id='ordnode_size_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'))
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
