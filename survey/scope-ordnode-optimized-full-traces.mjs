import {sha,line,json} from '../tools/environment.mjs';
import {linearScript} from '../tools/linear-search.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import{join,resolve}from'node:path';import{mkdirSync}from'node:fs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],mul=(x,y)=>['*',x,y],s=x=>['s',x],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],eq=(a,b)=>['=',a,b];
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g};
const forms=[],proofs=[];
function linear(name,n,hs,g){const f=wrap(n,hs,g),p=linearScript(f);if(!p.proof)throw Error(name+': '+JSON.stringify(p));forms.push(f);proofs.push(p.proof)}
linear('cached singleton left zero',2,[le(s(add(v(1),v(0))),1)],eq(v(1),0));
linear('cached singleton right zero',2,[le(s(add(v(1),v(0))),1)],eq(v(0),0));
linear('positive subtree sizes sum large',2,[lt(0,v(1)),lt(0,v(0))],lt(1,add(v(1),v(0))));
linear('positive subtree cached parent large',2,[lt(0,v(1)),lt(0,v(0))],lt(1,s(add(v(1),v(0)))));
linear('heavy rotation cannot have singleton inner remainder',2,[lt(0,v(1)),le(v(0),1),lt(mul(3,v(1)),s(v(0)))],'bot');
const src='survey/finite-data/ordnode-size/receipt';const t=json(src+'/task.json'),p=json(src+'/proof.json');forms.unshift(t[1]);proofs.unshift(p[2][0]==='library'?p[2][2]:p[2]);
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=proofs.reduceRight((r,l)=>['both',l,r]),task=['pa',ast,'?'],id='ordnode_optimized_full_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'))
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
