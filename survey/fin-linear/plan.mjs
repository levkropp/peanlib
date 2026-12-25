import {read,here,json,sha,line,run} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {translation} from '../../survey/translate.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
import {writeFileSync} from 'node:fs'
const cat=loadCatalog(),named=new Map()
for(const {decls} of cat.files.values())for(const [n,,k] of decls)if(k==='t'){named.set(n,(named.get(n)??0)+1)}
const covered=new Set([...json('sources/ports.json').map(([n])=>n),...json('sources/scope-evidence.json').entries.map(x=>x.source)])
const candidates=read('.work/fin-linear-stage/candidates.ndjson').trim().split('\n').map(JSON.parse)
let accepted=[],rejected={}
for(const [name,[type,[binders,[args,[ast,finEq]]]]] of candidates){
 if(named.get(name)!==1||covered.has(name))continue
  // Remove only vacuous outer number binders from the unpinned candidate.
 let a=ast, n=0
 while(a[0]==='all'){n++;a=a[1]}
 const mentioned=new Set()
 function visit(t){if(Array.isArray(t)){if(t[0]==='v')mentioned.add(t[1]);else for(const x of t.slice(1))visit(x)}}
 visit(a)
 const keep=[...mentioned].sort((a,b)=>a-b),reindex=new Map(keep.map((i,j)=>[i,j]))
 function convert(t){return !Array.isArray(t)?t:t[0]==='v'?['v',reindex.get(t[1])]:[t[0],...t.slice(1).map(convert)]}
 a=convert(a);for(const _ of keep)a=['all',a]
 const pickedArgs=args.slice(0,n).filter((_,i)=>mentioned.has(n-i-1)).concat(args.slice(n))
 let task
 try{task=translation(a).task}catch{continue}
 let f=task[1],pre=[]
 while(f[0]==='all'||f[0]==='imp'){pre.push(f[0]==='all'?'gen':'intro');f=f[f.length-1]}
 let proof
 if(f[0]==='='&&JSON.stringify(f[1])===JSON.stringify(f[2])) proof=pre.reduceRight((d,k)=>[k,d],'ring')
 else {const result=linearScript(task[1]);proof=result.proof;if(!proof){rejected[result.reason]=(rejected[result.reason]??0)+1;continue}}
 accepted.push({name,type,binders,args:pickedArgs,ast:a,finEq,task,proof,id:'fin_'+sha(line(task)).slice(0,16)})
}
writeFileSync(here('.work/fin-linear-stage/plans2.json'),JSON.stringify(accepted,null,2)+'\n')
console.log(accepted.length,'candidate matches in authoritative Mathlib inventory;',new Set(accepted.map(r=>r.id)).size,'distinct PA targets',rejected)

