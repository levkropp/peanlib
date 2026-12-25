import {read,here,json,sha,line} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {translation} from '../../survey/translate.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
import {writeFileSync} from 'node:fs'
const cat=loadCatalog(),named=new Map()
for(const {decls} of cat.files.values())for(const [n,,k] of decls)if(k==='t')named.set(n,(named.get(n)??0)+1)
const covered=new Set([...json('sources/ports.json').map(([n])=>n),...json('sources/scope-evidence.json').entries.map(x=>x.source)])
const candidates=read('.work/fin-linear2/candidates.ndjson').trim().split('\n').map(JSON.parse)
let accepted=[],rejected={}
const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y)
const atomic=x=>Array.isArray(x)&&['=','le','lt'].includes(x[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g}
function search(n,hs,goal,depth=0){
 if(depth>15)return null
 if(hs.some(h=>same(h,goal)))return 'hyp'
 if(goal?.[0]==='='&&same(goal[1],goal[2]))return 'ring'
 if(goal?.[0]==='and'){
  const p=search(n,hs,goal[1],depth+1),q=search(n,hs,goal[2],depth+1)
  return p&&q?['both',p,q]:null
 }
 if(goal?.[0]==='iff'){
  const p=search(n,[...hs,goal[1]],goal[2],depth+1),q=search(n,[...hs,goal[2]],goal[1],depth+1)
  return p&&q?['both',['intro',p],['intro',q]]:null
 }
 if(goal?.[0]==='not'||goal?.[0]==='imp'){
  const p=search(n,[...hs,goal[1]],goal[0]==='not'?'bot':goal[2],depth+1)
  return p?['intro',p]:null
 }
 if(goal==='bot'){
  if(hs.includes('bot'))return 'hyp'
  for(const h of hs){
   const neg=h?.[0]==='not'?h[1]:h?.[0]==='imp'&&h[2]==='bot'?h[1]:null
   if(!neg)continue
   const p=search(n,hs,neg,depth+1)
   if(p)return ['mp',neg,'hyp',p]
  }
 }
 if(!(atomic(goal)||goal==='bot'))return null
 const rels=hs.filter(atomic)
 const r=linearScript(wrap(n,rels,goal));if(!r.proof){rejected[r.reason]=(rejected[r.reason]??0)+1;return null}
 let d=r.proof;for(let i=0;i<n+rels.length;i++)d=d[1]
 return d
}
function conv(c,e,dir,depth=0){
 const a='( '+e+' )',v='h'+depth
 if(c==='id')return a
 if(c==='finEq')return dir==='to'?'(by have fin_value_equality := congrArg Fin.val '+a+'; exact fin_value_equality)':'(Fin.eq_of_val_eq '+a+')'
 if(c==='notLe')return dir==='to'?'(Nat.lt_of_not_ge '+a+')':'(Nat.not_le_of_lt '+a+')'
 if(c==='notLt')return dir==='to'?'(Nat.le_of_not_gt '+a+')':'(Nat.not_lt_of_ge '+a+')'
 if(c==='true')throw Error('True conversion not supported')
 const rev=dir==='to'?'from':'to'
 if(c[0]==='not')return '(fun '+v+' => '+a+' '+conv(c[1],v,rev,depth+1)+')'
 if(c[0]==='and')return '(And.intro '+conv(c[1],a+'.1',dir,depth+1)+' '+conv(c[2],a+'.2',dir,depth+1)+')'
 if(c[0]==='iff')return '(Iff.intro (fun '+v+' => '+conv(c[2],a+'.mp '+conv(c[1],v,rev,depth+1),dir,depth+1)+') (fun '+v+' => '+conv(c[1],a+'.mpr '+conv(c[2],v,rev,depth+1),dir,depth+1)+'))'
 throw Error('Unsupported conversion '+JSON.stringify(c))
}
for(const [name,[type,[binders,[args,[ast,[conversion,bridges]]]]]] of candidates){
 if(named.get(name)!==1||covered.has(name))continue
 let a=ast,n=0
 while(a[0]==='all'){n++;a=a[1]}
 const mentioned=new Set()
 function visit(t){if(Array.isArray(t)){if(t[0]==='v')mentioned.add(t[1]);else for(const x of t.slice(1))visit(x)}}
 visit(a)
 const keep=[...mentioned].sort((a,b)=>a-b),reindex=new Map(keep.map((i,j)=>[i,j]))
 function convert(t){return !Array.isArray(t)?t:t[0]==='v'?['v',reindex.get(t[1])]:[t[0],...t.slice(1).map(convert)]}
 a=convert(a);for(const _ of keep)a=['all',a]
 let pickedArgs,host
 try{pickedArgs=args.filter((_,i)=>mentioned.has(n-i-1)).concat(bridges.map(([c,e])=>conv(c,e,'to')));host=conv(conversion,'certificate','from')}catch{continue}
 let task
 try{task=translation(a).task}catch{continue}
 let f=task[1],hs=[],arity=0
 while(f[0]==='all'){arity++;f=f[1]}
 // Scanner knows the number of source proof premises, so nested target logical
 // structure is not confused with the outer guard context.
 for(let i=0;i<bridges.length;i++){if(f[0]!=='imp')throw Error(name+' invalid guard shape');hs.push(f[1]);f=f[2]}
 let proof=search(arity,hs,f)
 if(!proof)continue
 for(const _ of hs)proof=['intro',proof];for(let i=0;i<arity;i++)proof=['gen',proof]
 accepted.push({name,type,binders,args:pickedArgs,ast:a,conversion,host,task,proof,id:'logic_'+sha(line(task)).slice(0,16)})
}
writeFileSync(here('.work/fin-linear2/plans.json'),JSON.stringify(accepted,null,2)+'\n')
console.log(accepted.length,'candidate matches in authoritative Mathlib inventory;',new Set(accepted.map(r=>r.id)).size,'distinct PA targets',rejected)


