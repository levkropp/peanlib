import {read,here,json,sha,line} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {translation} from '../../survey/translate.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
import {arithmeticSource} from '../../tools/natural.mjs'
import {writeFileSync} from 'node:fs'
const cat=loadCatalog(),named=new Map()
for(const {decls} of cat.files.values())for(const [n,,k] of decls)if(k==='t')named.set(n,(named.get(n)??0)+1)
const covered=new Set([...json('sources/ports.json').map(([n])=>n),...json('sources/scope-evidence.json').entries.map(x=>x.source)])
const candidates=read('.work/fin-bounded3/candidates.ndjson').trim().split('\n').map(JSON.parse)
let accepted=[],rejected={},budget=0
const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y)
const atomic=x=>Array.isArray(x)&&['=','le','lt'].includes(x[0])
const binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return ['v',t[1]>=depth?t[1]+d:t[1]]
 if(binder(t))return [t[0],shift(t[1],d,depth+1)]
 return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]
}
function instantiate(t,w,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return t[1]===depth?shift(w,depth):['v',t[1]>depth?t[1]-1:t[1]]
 if(binder(t))return [t[0],instantiate(t[1],w,depth+1)]
 return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]
}
function witnessTerms(n,body){
 const out=[...Array.from({length:n},(_,i)=>['v',i]),0,1,2,3]
 function collect(x){
  if(!Array.isArray(x)||binder(x))return
  if(x[0]==='='){
   for(const [a,b]of [[x[1],x[2]],[x[2],x[1]]]){
    if(same(a,['v',0])&&!JSON.stringify(b).includes('["v",0]'))out.unshift(shift(b,-1))
   }
  } else for(const a of x.slice(1))collect(a)
 }
 collect(body)
 for(let i=0;i<n;i++)out.push(['s',['v',i]])
 const seen=new Set();return out.filter(x=>{const k=JSON.stringify(x);if(seen.has(k))return false;seen.add(k);return true})
}
function search(n,hs,goal,depth=0){
 if(depth>18||++budget>1500)return null
 if(hs.some(h=>same(h,goal)))return 'hyp'
 if(goal?.[0]==='='&&same(goal[1],goal[2]))return 'ring'
 if(goal?.[0]==='and'){
  const p=search(n,hs,goal[1],depth+1),q=search(n,hs,goal[2],depth+1)
  if(p&&q)return ['both',p,q]
 }
 if(goal?.[0]==='iff'){
  const p=search(n,[...hs,goal[1]],goal[2],depth+1),q=search(n,[...hs,goal[2]],goal[1],depth+1)
  if(p&&q)return ['both',['intro',p],['intro',q]]
 }
 if(goal?.[0]==='not'||goal?.[0]==='imp'){
  const p=search(n,[...hs,goal[1]],goal[0]==='not'?'bot':goal[2],depth+1)
  if(p)return ['intro',p]
 }
 if(goal?.[0]==='all'){
  const p=search(n+1,hs.map(h=>shift(h)),goal[1],depth+1)
  if(p)return ['gen',p]
 }
 if(goal?.[0]==='ex'){
  for(const w of witnessTerms(n,goal[1])){
   const p=search(n,hs,instantiate(goal[1],w),depth+1)
   if(p)return ['witness',w,p]
  }
 }
 if(goal==='bot'){
  if(hs.includes('bot'))return 'hyp'
  for(const h of hs){
   const neg=h?.[0]==='not'?h[1]:h?.[0]==='imp'&&h[2]==='bot'?h[1]:null
   if(!neg||same(neg,'bot'))continue
   const p=search(n,hs,neg,depth+1)
   if(p)return ['mp',neg,'hyp',p]
  }
 }
 if(atomic(goal)||goal==='bot'){
  const rels=hs.filter(atomic)
  const r=linearScript(wrap(n,rels,goal))
  if(r.proof){let d=r.proof;for(let i=0;i<n+rels.length;i++)d=d[1];return d}
  rejected[r.reason]=(rejected[r.reason]??0)+1
 }
 // Explicit checked elimination for conjunction and existential premises.
 for(let i=0;i<hs.length;i++){
  const h=hs[i],rest=hs.filter((_,j)=>i!==j)
  if(h?.[0]==='and'&&!hs.some(q=>same(q,h[1]))&&!hs.some(q=>same(q,h[2]))){
   const p=search(n,[...rest,h[1],h[2]],goal,depth+1)
   if(p)return ['have',h[1],['left',h[2],'hyp'],['have',h[2],['right',h[1],'hyp'],p]]
  }
  if(h?.[0]==='ex'){
   const p=search(n+1,[...rest.map(x=>shift(x)),h[1]],shift(goal),depth+1)
   if(p)return ['obtain',h[1],'hyp',p]
  }
  const a=h?.[0]==='not'?h[1]:h?.[0]==='imp'&&h[2]==='bot'?h[1]:null
  if(a&&['lt','le'].includes(a[0])){
   const q=[a[0]==='lt'?'le':'lt',a[2],a[1]]
   if(!hs.some(x=>same(x,q))){
    const p=search(n,[...hs,q],goal,depth+1)
    if(p)return ['have',q,['mp',h,['use',a[0]==='lt'?'rp_not_lt':'rp_not_le',a[1],a[2]],'hyp'],p]
   }
  }
 }
 // If an inconsistent arithmetic context is found, use the ordinary absurd
 // proof, rather than assuming unsupported data.
 if(goal!=='bot'&&atomic(goal)){
  const rels=hs.filter(atomic),r=linearScript(wrap(n,rels,'bot'))
  if(r.proof){let d=r.proof;for(let i=0;i<n+rels.length;i++)d=d[1];return ['absurd',d]}
 }
 return null
}
function conv(c,e,dir,depth=0){
 const a='( '+e+' )',v='h'+depth,w='w'+depth,h='b'+depth,p='p'+depth
 if(c==='id')return a
 if(c==='finEq')return dir==='to'?'(by have fin_value_equality := congrArg Fin.val '+a+'; exact fin_value_equality)':'(Fin.eq_of_val_eq '+a+')'
 if(c==='notLe')return dir==='to'?'(Nat.lt_of_not_ge '+a+')':'(Nat.not_le_of_lt '+a+')'
 if(c==='notLt')return dir==='to'?'(Nat.le_of_not_gt '+a+')':'(Nat.not_lt_of_ge '+a+')'
 if(c==='true')throw Error('True conversion not supported')
 if(c==='nonemptyFin')return dir==='to'?'(match '+a+' with | ⟨'+w+'⟩ => ⟨'+w+'.val, '+w+'.isLt, rfl⟩)':'(match '+a+' with | ⟨'+w+', '+h+', _⟩ => ⟨⟨'+w+', '+h+'⟩⟩)'
 const rev=dir==='to'?'from':'to'
 if(c[0]==='not')return '(fun '+v+' => '+a+' '+conv(c[1],v,rev,depth+1)+')'
 if(c[0]==='imp')return '(fun '+v+' => '+conv(c[2],a+' '+conv(c[1],v,rev,depth+1),dir,depth+1)+')'
 if(c[0]==='and')return '(And.intro '+conv(c[1],a+'.1',dir,depth+1)+' '+conv(c[2],a+'.2',dir,depth+1)+')'
 if(c[0]==='iff')return '(Iff.intro (fun '+v+' => '+conv(c[2],a+'.mp '+conv(c[1],v,rev,depth+1),dir,depth+1)+') (fun '+v+' => '+conv(c[1],a+'.mpr '+conv(c[2],v,rev,depth+1),dir,depth+1)+'))'
 if(c[0]==='existsNat')return '(match '+a+' with | ⟨'+w+', '+p+'⟩ => ⟨'+w+', '+conv(c[1],p,dir,depth+1)+'⟩)'
 if(c[0]==='existsFin')return dir==='to'?'(match '+a+' with | ⟨'+w+', '+p+'⟩ => ⟨'+w+'.val, '+w+'.isLt, '+conv(c[1],p,dir,depth+1)+'⟩)':'(match '+a+' with | ⟨'+w+', '+h+', '+p+'⟩ => ⟨⟨'+w+', '+h+'⟩, '+conv(c[1],p,dir,depth+1)+'⟩)'
 if(c[0]==='forallNat')return '(fun '+w+' => '+conv(c[1],a+' '+w,dir,depth+1)+')'
 if(c[0]==='forallFin')return dir==='to'?'(fun '+w+' '+h+' => '+conv(c[1],a+' ⟨'+w+', '+h+'⟩',dir,depth+1)+')':'(fun '+w+' => '+conv(c[1],a+' '+w+'.val '+w+'.isLt',dir,depth+1)+')'
 if(c[0]==='or')return dir==='to'?'(fun '+h+' => '+a+'.elim (fun '+v+' => False.elim ('+h+' '+conv(c[1],v,'to',depth+1)+')) (fun '+p+' => '+conv(c[2],p,'to',depth+1)+'))':'((Decidable.em _).elim (fun '+v+' => Or.inl '+conv(c[1],v,'from',depth+1)+') (fun '+h+' => Or.inr '+conv(c[2],a+' '+h,'from',depth+1)+'))'
 throw Error('Unsupported conversion '+JSON.stringify(c))
}
for(const [name,[type,[binders,[args,[ast,[conversion,bridges]]]]]] of candidates){
 if(named.get(name)!==1||covered.has(name))continue
 // Only admit newly supported bounded/disjunctive source shapes in this pass.
 if(!JSON.stringify([conversion,bridges]).match(/existsNat|existsFin|forallNat|forallFin|nonemptyFin|"or"/))continue
 let a=ast,n=args.length
 for(let i=0;i<n;i++){if(a[0]!=='all')throw Error(name+' invalid number binder');a=a[1]}
 const mentioned=new Set()
 function visit(t,d=0){if(Array.isArray(t)){if(t[0]==='v'){if(t[1]>=d)mentioned.add(t[1]-d)}else if(binder(t))visit(t[1],d+1);else for(const x of t.slice(1))visit(x,d)}}
 visit(a)
 const keep=[...mentioned].sort((a,b)=>a-b),reindex=new Map(keep.map((i,j)=>[i,j]))
 function convert(t,d=0){return !Array.isArray(t)?t:t[0]==='v'?['v',t[1]<d?t[1]:reindex.get(t[1]-d)+d]:binder(t)?[t[0],convert(t[1],d+1)]:[t[0],...t.slice(1).map(x=>convert(x,d))]}
 a=convert(a);for(const _ of keep)a=['all',a]
 let pickedArgs,host
 try{pickedArgs=args.filter((_,i)=>mentioned.has(n-i-1)).concat(bridges.map(([c,e])=>conv(c,e,'to')));host=conv(conversion,'certificate','from')}catch{continue}
 let task
 try{task=translation(a).task;if(!arithmeticSource(task))continue}catch{continue}
 let f=task[1],hs=[],arity=keep.length
 for(let i=0;i<arity;i++)f=f[1]
 for(let i=0;i<bridges.length;i++){if(f[0]!=='imp')throw Error(name+' invalid guard shape');hs.push(f[1]);f=f[2]}
 budget=0
 let proof=search(arity,hs,f)
 if(!proof)continue
 for(const _ of hs)proof=['intro',proof];for(let i=0;i<arity;i++)proof=['gen',proof]
 accepted.push({name,type,binders,args:pickedArgs,ast:a,conversion,host,task,proof,id:'bounded_'+sha(line(task)).slice(0,16)})
}
writeFileSync(here('.work/fin-bounded3/plans.json'),JSON.stringify(accepted,null,2)+'\n')
console.log(accepted.length,'candidate matches in authoritative Mathlib inventory;',new Set(accepted.map(r=>r.id)).size,'distinct PA targets',rejected)
