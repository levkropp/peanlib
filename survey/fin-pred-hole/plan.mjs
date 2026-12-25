import {read,here,json,sha,line} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {translation} from '../../survey/translate.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
import {arithmeticSource} from '../../tools/natural.mjs'
import {writeFileSync} from 'node:fs'
import {specializeLibrary} from './specialize.mjs'
import {cleanSignature} from './signature.mjs'
const cat=loadCatalog(),named=new Map()
for(const {decls} of cat.files.values())for(const [n,,k] of decls)if(k==='t')named.set(n,(named.get(n)??0)+1)
const covered=new Set([...json('sources/ports.json').map(([n])=>n),...json('sources/scope-evidence.json').entries.map(x=>x.source)])
for(const p of json('.work/fin-gcd6/plans-first.json')) covered.add(p.name)
const started=performance.now()
const candidates=read('.work/fin-gcd6/candidates.ndjson').trim().split('\n').map(JSON.parse)
let accepted=[],rejected={},budget=0,activeGraphs=[],activeArity=0,uniqueDepth=0,libraryDepth=0,dneDepth=0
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
function polynomial(t){
 if(typeof t==='number')return new Map([['',BigInt(t)]])
 if(t[0]==='v')return new Map([[String(t[1]),1n]])
 function sum(a,b){const m=new Map(a);for(const[k,v]of b)m.set(k,(m.get(k)??0n)+v);return m}
 if(t[0]==='s')return sum(polynomial(t[1]),new Map([['',1n]]))
 if(t[0]==='+')return sum(polynomial(t[1]),polynomial(t[2]))
 if(t[0]==='*'){const m=new Map();for(const [a,x] of polynomial(t[1]))for(const[b,y]of polynomial(t[2])){if(m.size>100)throw Error('poly budget');const k=[...a.split(','),...b.split(',')].filter(Boolean).sort().join(',');m.set(k,(m.get(k)??0n)+x*y)}return m}
 throw Error('unsupported polynomial')
}
const linearTerm=t=>{try{return [...polynomial(t)].every(([k,v])=>v===0n||!k.includes(','))}catch{return false}}
const linearRel=t=>atomic(t)&&linearTerm(t[1])&&linearTerm(t[2])
function polyEq(a,b){try{const x=polynomial(a),y=polynomial(b);return [...new Set([...x.keys(),...y.keys()])].every(k=>(x.get(k)??0n)===(y.get(k)??0n))}catch{return false}}
const termEq=(x,y)=>['=',x,y],lte=(x,y)=>['le',x,y],lt=(x,y)=>['lt',x,y],imp=(x,y)=>['imp',x,y],and=(x,y)=>['and',x,y],add=(x,y)=>['+',x,y],mul=(x,y)=>['*',x,y]
const dvd=(a,b)=>['ex',termEq(mul(shift(a),['v',0]),shift(b))]
function graphFormula(tag,x,y,z,zero){
 switch(tag){
 case 'gcd':return and(dvd(z,x),and(dvd(z,y),['all',imp(dvd(['v',0],shift(x)),imp(dvd(['v',0],shift(y)),dvd(['v',0],shift(z))))]))
 case 'lcm':return and(dvd(x,z),and(dvd(y,z),['all',imp(dvd(shift(x),['v',0]),imp(dvd(shift(y),['v',0]),dvd(shift(z),['v',0])))]))
 case 'sub':return and(imp(lte(y,x),termEq(add(y,z),x)),imp(lte(x,y),termEq(z,zero)))
 case 'min':return and(imp(lte(x,y),termEq(z,x)),imp(lte(y,x),termEq(z,y)))
 case 'max':return and(imp(lte(x,y),termEq(z,y)),imp(lte(y,x),termEq(z,x)))
 case 'div':return and(imp(termEq(y,zero),termEq(z,zero)),imp(lt(zero,y),['ex',and(lt(['v',0],shift(y)),termEq(add(mul(shift(y),shift(z)),['v',0]),shift(x)))]))
 case 'mod':return and(imp(termEq(y,zero),termEq(z,x)),imp(lt(zero,y),and(lt(z,y),['ex',termEq(add(mul(shift(y),['v',0]),shift(z)),shift(x))])))
 }
}
const uniqueNames={sub:'sub_unique',min:'min_unique',max:'max_unique',div:'quotient_unique',mod:'remainder_unique',gcd:'gcd_unique',lcm:'lcm_unique'}
function search(n,hs,goal,depth=0){
 if(depth>25||++budget>1200)return null
 if(hs.some(h=>same(h,goal)))return 'hyp'
 if(goal?.[0]==='='&&polyEq(goal[1],goal[2]))return 'ring'
 if(libraryDepth===0){libraryDepth++;const p=specializeLibrary(hs,goal,h=>search(n,hs,h,depth+1));libraryDepth--;if(p)return p}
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
 if(linearRel(goal)||goal==='bot'){
  const rels=hs.filter(linearRel)
  const r=linearScript(wrap(n,rels,goal))
  if(r.proof){let d=r.proof;for(let i=0;i<n+rels.length;i++)d=d[1];return d}
  rejected[r.reason]=(rejected[r.reason]??0)+1
 }
 // Explicit checked elimination for conjunction and existential premises.
 for(let i=0;i<hs.length;i++){
  const h=hs[i],rest=hs.filter((_,j)=>i!==j)
  if(h?.[0]==='and'&&(!hs.some(q=>same(q,h[1]))||!hs.some(q=>same(q,h[2])))){
   const p=search(n,[...rest,h[1],h[2]],goal,depth+1)
   if(p)return ['have',h[1],['left',h[2],'hyp'],['have',h[2],['right',h[1],'hyp'],p]]
  }
  // Unpack individual graph guards by PA modus ponens after solving their
  // order hypotheses; the arithmetic solver itself never sees Nat.sub.
  if(h?.[0]==='imp'&&linearRel(h[1])&&!hs.some(x=>same(x,h[2]))){
   const rels=hs.filter(linearRel)
   const r=linearScript(wrap(n,rels,h[1]))
   if(r.proof){let dp=r.proof;for(let j=0;j<n+rels.length;j++)dp=dp[1]
    const p=search(n,[...rest,h[2]],goal,depth+1)
    if(p)return ['have',h[2],['mp',h[1],'hyp',dp],p]
   }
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
 // Uniqueness specialization using a proved alternative graph.
 if(goal?.[0]==='='&&uniqueDepth===0){
  for(const g of activeGraphs){
   const d=n-activeArity,x=shift(g.x,d),y=shift(g.y,d),z=shift(g.z,d),h=graphFormula(g.tag,x,y,z,0)
   if(!hs.some(q=>same(q,h)))continue
   let w=null,rev=false
   if(same(goal[1],z))w=goal[2];else if(same(goal[2],z)){w=goal[1];rev=true}
   if(w===null)continue
   const alt=graphFormula(g.tag,x,y,w,0)
   uniqueDepth++;const p=search(n,hs,alt,depth+1);uniqueDepth--
   if(p){const u=['mp',alt,['mp',h,['use',uniqueNames[g.tag],x,y,z,w],'hyp'],p];return rev?['symm',u]:u}
  }
 }
 // A disequality plus a bounded natural range can be used constructively
 // through the ordinary PA double-negation rule. Never assume an order fact
 // from a negative atom without proving the contradiction.
 if(dneDepth===0&&linearRel(goal)&&hs.some(h=>h?.[0]==='not'&&h[1]?.[0]==='=')){
  dneDepth++;const p=search(n,[...hs,['not',goal]],'bot',depth+1);dneDepth--
  if(p)return ['dne',['intro',p]]
 }
 // Explicit PA excluded-middle split only on an unsolved graph order.
 for(const h of hs){
  if(h?.[0]!=='imp'||!linearRel(h[1]))continue
  const p=h[1],np=['not',p]
  if(hs.some(x=>same(x,p)||same(x,np)))continue
  const yes=search(n,[...hs,p],goal,depth+1),no=yes&&search(n,[...hs,np],goal,depth+1)
  if(yes&&no)return ['dne',['intro',['mp',np,['intro',['mp',goal,'hyp',no]],['intro',['mp',goal,'hyp',yes]]]]]
 }
 // If an inconsistent arithmetic context is found, use the ordinary absurd
 // proof, rather than assuming unsupported data.
 if(goal!=='bot'&&atomic(goal)){
  const rels=hs.filter(linearRel),r=linearScript(wrap(n,rels,'bot'))
  if(r.proof){let d=r.proof;for(let i=0;i<n+rels.length;i++)d=d[1];return ['absurd',d]}
 }
 return null
}
function conv(c,e,dir,depth=0){
 const a='( '+e+' )',v='h'+depth,w='w'+depth,h='b'+depth,p='p'+depth
 if(c==='id')return a
 if(c==='dvd')return dir==='to'?'(Peanlib.SubgraphSupport.dvdGraph.mp '+a+')':'(Peanlib.SubgraphSupport.dvdGraph.mpr '+a+')'
 if(c==='finEq'||c?.[0]==='finEq')return dir==='to'?'(by have fin_value_equality := congrArg Fin.val '+a+'; exact fin_value_equality)':'(Fin.eq_of_val_eq '+a+')'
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
for(const [name,[type,[binders,[args,[ast,[conversion,[bridges,signature]]]]]]] of candidates){
 if(named.get(name)!==1||covered.has(name)||/^(?:NNRat|PNat|ZMod|Int|Rat|List|Multiset|Finset|Array)\./.test(name))continue
 let a=ast,n=args.length
 for(let i=0;i<n;i++){if(a[0]!=='all')throw Error(name+' invalid number binder');a=a[1]}
 // Hoist only graph results depending on the source's outer numeral variables.
 // Every graph operation gets a fresh natural output and a proved total graph
 // hypothesis. Operations underneath nested numeric quantifiers are excluded.
 const graphs=[],ids=new Map()
 function flatten(t){
  if(!Array.isArray(t))return t
  if(t[0]==='all'||t[0]==='ex')throw Error('nested quantifier')
  if(t[0]==='v')return ['old',t[1]]
  if(['sub','min','max','div','mod','gcd','lcm'].includes(t[0])){
   const x=flatten(t[1]),y=flatten(t[2]),k=JSON.stringify([t[0],x,y])
   if(!ids.has(k)){ids.set(k,graphs.length);graphs.push([t[0],x,y])}
   return ['graph',ids.get(k)]
  }
  return [t[0],...t.slice(1).map(flatten)]
 }
 let body
 try{body=flatten(a)}catch{continue}
 // Every modular result also carries the exact truncated subtraction x-y,
 // an ordinary total PA graph, so quotient-one branches can be derived.
 const modSub=new Map()
 for(const [i,[tag,x,y]] of [...graphs].entries()) if(tag==='mod'){
  const key=JSON.stringify(['sub',x,y]);if(!ids.has(key)){ids.set(key,graphs.length);graphs.push(['sub',x,y])}
  modSub.set(i,ids.get(key))
 }
 if(graphs.length>10)continue
 const old=new Set()
 function oldVisit(t){if(Array.isArray(t)){if(t[0]==='old')old.add(t[1]);else for(const x of t.slice(1))oldVisit(x)}}
 oldVisit(body);for(const [,x,y]of graphs){oldVisit(x);oldVisit(y)}
 const keep=[...old].sort((a,b)=>a-b),oldIndex=new Map(keep.map((i,j)=>[i,j])),k=graphs.length
 function numeralize(t){
  if(!Array.isArray(t))return t
  if(t[0]==='old')return ['v',k+oldIndex.get(t[1])]
  if(t[0]==='graph')return ['v',k-1-t[1]]
  return [t[0],...t.slice(1).map(numeralize)]
 }
 const hostTerms=[]
 function hostTerm(t){
  if(t[0]==='old')return '('+args[n-1-t[1]]+')'
  if(t[0]==='graph')return hostTerms[t[1]]
  if(t[0]==='num')return '('+t[1]+':Nat)'
  if(t[0]==='s')return '(Nat.succ '+hostTerm(t[1])+')'
  if(t[0]==='+'||t[0]==='*')return '('+hostTerm(t[1])+' '+t[0]+' '+hostTerm(t[2])+')'
  throw Error('unsupported graph term '+JSON.stringify(t))
 }
 let graphProofs=[],pickedArgs,host
 try{
  for(const [tag,x,y] of graphs){const a=hostTerm(x),b=hostTerm(y);const infix={sub:'-',div:'/',mod:'%'}[tag];hostTerms.push(infix?'('+a+' '+infix+' '+b+')':'('+(['gcd','lcm'].includes(tag)?'Nat.':'')+tag+' '+a+' '+b+')');graphProofs.push('(Peanlib.SubgraphSupport.'+tag+'Graph '+a+' '+b+')')}
  pickedArgs=args.filter((_,i)=>old.has(n-i-1)).concat(hostTerms,graphProofs,bridges.map(([c,e])=>conv(c,e,'to')))
  host=conv(conversion,'certificate','from')
 }catch{continue}
 const gs=graphs.map(([tag,x,y],i)=>graphFormula(tag,numeralize(x),numeralize(y),['v',k-1-i],['num','0']))
 a=numeralize(body)
 for(const g of [...gs].reverse())a=['imp',g,a]
 const arity=k+keep.length
 for(let i=0;i<arity;i++)a=['all',a]
 let task
 try{task=translation(a).task;if(!arithmeticSource(task))continue}catch{continue}
 let f=task[1],hs=[]
 for(let i=0;i<arity;i++)f=f[1]
 for(let i=0;i<gs.length+bridges.length;i++){if(f[0]!=='imp')throw Error(name+' invalid guard shape');hs.push(f[1]);f=f[2]}
 // Reuse the already PA-certified unconditional sub_le graph law as a
 // checked derived inequality. This does not create a new trusted rule.
 function toTerm(t){let f=['=',t,t];for(let i=0;i<arity;i++)f=['all',f];let lower=translation(f).task[1];for(let i=0;i<arity;i++)lower=lower[1];return lower[1]}
 activeArity=arity;activeGraphs=graphs.map(([tag,x,y],i)=>({tag,x:toTerm(numeralize(x)),y:toTerm(numeralize(y)),z:['v',k-1-i],h:hs[i]}))
 const derives=[]
 // Project both total subtraction/min/max guard equations upfront.
 for(const g of activeGraphs.filter(x=>['sub','min','max'].includes(x.tag))){
  const a=g.h[1],b=g.h[2];derives.push({fact:a,proof:['left',b,'hyp']},{fact:b,proof:['right',a,'hyp']})
 }
 function lin(hs,goal){let p=linearScript(wrap(arity,hs,goal)).proof;if(!p)throw Error('linear branch failed');for(let i=0;i<arity+hs.length;i++)p=p[1];return p}
 for(const [i,j]of modSub){
   const g=activeGraphs[i],s=activeGraphs[j],x=g.x,y=g.y,z=g.z,w=s.z
   const lo=lte(y,x),hi=lt(x,add(y,y)),sum=termEq(add(y,w),x),alt=graphFormula('mod',x,y,w,0)
   try{
    const altProof=['both',['intro',lin([sum,termEq(y,0)],termEq(w,x))],['intro',['both',lin([sum,hi],lt(w,y)),['witness',1,lin([sum],termEq(add(mul(y,1),w),x))]]]]
    const proof=['intro',['intro',['have',sum,['mp',lo,['mp',s.h,['use','sub_add_cancel',x,y,w],'hyp'],'hyp'],['mp',alt,['mp',g.h,['use','remainder_unique',x,y,z,w],'hyp'],altProof]]]]
    derives.push({fact:imp(lo,imp(hi,termEq(z,w))),proof})
   }catch{}
 }
 for(const g of activeGraphs){const rule={sub:'sub_le',mod:'remainder_le',div:'quotient_lower'}[g.tag];if(rule){const fact=g.tag==='div'?lte(mul(g.y,g.z),g.x):lte(g.z,g.x);derives.push({fact,proof:['mp',g.h,['use',rule,g.x,g.y,g.z],'hyp']})}}
 for(const g of activeGraphs.filter(x=>['gcd','lcm'].includes(x.tag))){const l=g.tag==='gcd'?dvd(g.z,g.x):dvd(g.x,g.z),r=g.tag==='gcd'?dvd(g.z,g.y):dvd(g.y,g.z);for(const [side,fact]of [['left',l],['right',r]])derives.push({fact,proof:['mp',g.h,['use',g.tag==='gcd'?'gcd_dvd_'+side:'dvd_lcm_'+side,g.x,g.y,g.z],'hyp']})}
 for(const g of activeGraphs.filter(x=>['div','mod'].includes(x.tag))){
  const {x,y,z,h}=g
  if(x===0){const law=g.tag==='div'?'quotient_zero':'remainder_zero';derives.push({fact:termEq(z,0),proof:['mp',h,['use',law,y,z],'hyp']})}
  if(y===0){const law=g.tag==='div'?'quotient_zero_divisor':'remainder_zero_divisor';derives.push({fact:termEq(z,g.tag==='div'?0:x),proof:['mp',h,['use',law,x,z],'hyp']})}
  const w=g.tag==='div'?0:x, alt=graphFormula(g.tag,x,y,w,0)
  const altProof=g.tag==='div'?['both',['intro','ring'],['intro',['witness',x,['both','hyp','ring']]]]:['both',['intro','ring'],['intro',['both','hyp',['witness',0,'ring']]]]
  const proof=['intro',['mp',alt,['mp',h,['use',uniqueNames[g.tag],x,y,z,w],'hyp'],altProof]]
  derives.push({fact:imp(lt(x,y),termEq(z,w)),proof})
 }
 for(const q of activeGraphs.filter(x=>x.tag==='div'))for(const r of activeGraphs.filter(x=>x.tag==='mod'))if(same(q.x,r.x)&&same(q.y,r.y))derives.push({fact:termEq(add(mul(q.y,q.z),r.z),q.x),proof:['mp',r.h,['mp',q.h,['use','quot_rem_identity',q.x,q.y,q.z,r.z],'hyp'],'hyp']})
 budget=0;uniqueDepth=0
 let proof=search(arity,[...hs,...derives.map(x=>x.fact)],f)
 if(!proof)continue
 for(const d of [...derives].reverse())proof=['have',d.fact,d.proof,proof]
 for(const _ of hs)proof=['intro',proof];for(let i=0;i<arity;i++)proof=['gen',proof]
 let stack=[proof],size=0;while(stack.length&&size<=200000){let q=stack.pop();size++;if(Array.isArray(q))for(const x of q)stack.push(x)}
 if(size>200000){console.log('proof over size budget',name);continue}
 let normalizedType=null;try{normalizedType=cleanSignature(signature)}catch{}
 accepted.push({name,type,binders,args:pickedArgs,ast:a,conversion,host,task,proof,normalizedType,id:'gcd_'+sha(line(task)).slice(0,16)})
}
accepted.sort((a,b)=>Number(b.args.some(t=>t.includes('SubgraphSupport.')))-Number(a.args.some(t=>t.includes('SubgraphSupport.'))))
writeFileSync(here('.work/fin-gcd6/plans-second.json'),JSON.stringify(accepted)+'\n')
console.log('elapsed_ms',Math.round(performance.now()-started));console.log(accepted.length,'candidate matches in authoritative Mathlib inventory;',new Set(accepted.map(r=>r.id)).size,'distinct PA targets',rejected)

