import {read,here,json,sha,line} from '../../tools/environment.mjs'
import {loadCatalog} from '../../survey/catalog.mjs'
import {translation} from './translate.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
import {arithmeticSource} from '../../tools/natural.mjs'
import {writeFileSync} from 'node:fs'
import {specializeLibrary} from './specialize-testbit.mjs'
import {cleanSignature} from './signature.mjs'
import {helpers} from './testbit-helpers.mjs'
const cat=loadCatalog(),named=new Map()
for(const {decls} of cat.files.values())for(const [n,,k] of decls)if(k==='t')named.set(n,(named.get(n)??0)+1)
const covered=new Set([...json('sources/ports.json').map(([n])=>n),...json('sources/scope-evidence.json').entries.map(x=>x.source),...JSON.parse(read('.work/nat-factorization11/plans.json')).map(x=>x.name),...JSON.parse(read('.work/nat-factorization11/plans-next.json')).map(x=>x.name),...JSON.parse(read('.work/nat-factorization11/plans-third.json')).map(x=>x.name),...JSON.parse(read('.work/nat-factorization11/plans-fourth.json')).map(x=>x.name),...JSON.parse(read('.work/nat-valuation10/plans.json')).map(x=>x.name),...JSON.parse(read('.work/nat-valuation10/plans-next.json')).map(x=>x.name)])
for(const r of JSON.parse(read('.work/nat-minfac12/plans.json')))covered.add(r.name)
for(const r of JSON.parse(read('.work/nat-minfac12/plans-next.json')))covered.add(r.name)
const started=performance.now()
const candidates=read('.work/nat-bit14/candidates.ndjson').trim().split('\n').map(JSON.parse).filter(([n])=>/^Nat\.(testBit_bit_succ|zero_of_testBit_eq_false|testBit_eq_false_of_lt|lt_of_testBit)$/.test(n))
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
 if(depth>20||++budget>500)return null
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
const bitRewriteMap={bit:'codeBit',div2:'codeDiv2',shiftLeft:'codeShiftLeft',shiftRight:'codeShiftRight',boolNot:'codeNot',boolAnd:'codeAnd',boolOr:'codeOr',boolXor:'codeXor',testBit:'codeTestBit',bodd:'codeBodd',shiftLeftFill:'codeFill',size:'codeSize'};
const tagRules=tree=>{const out=new Set();function visit(t){if(!Array.isArray(t))return;const r=bitRewriteMap[t[0]];if(r)out.add('Peanlib.BitView.'+r);for(const x of t.slice(1))visit(x)}visit(tree);return [...out]};
function arithmeticTransport(a,dir,isBool,depth,tree){
 const margin=' '.repeat(4+depth*2),next=margin+'  ',name='arithmeticValue'+depth;
 const rewrites=tagRules(tree);
 if(!rewrites.length)return isBool?'((Peanlib.BitView.codeEq _ _).'+(dir==='to'?'mp':'mpr')+' '+a+')':a;
 const setup=dir==='to'?'have '+name+' := '+(isBool?'(Peanlib.BitView.codeEq _ _).mp '+a:a):isBool?'apply (Peanlib.BitView.codeEq _ _).mpr':'';
 const rules=rewrites.map(x=>next+'| rewrite ['+x+']'+(dir==='to'?' at '+name:'')).join('\n');
 return '(by\n'+(setup?margin+setup+'\n':'')+margin+'repeat\n'+next+'first\n'+rules+'\n'+margin+'exact '+(dir==='to'?name:a)+')';
}
function conv(c,e,dir,depth=0,tree=[]){
 const a='( '+e+' )',v='h'+depth,w='w'+depth,h='b'+depth,p='p'+depth;
 if(c==='id'||c==='boolEq')return arithmeticTransport(a,dir,c==='boolEq',depth,tree);
 if(c==='prime')return '( (Peanlib.MathlibView.primeIff _).'+(dir==='to'?'mpr':'mp')+' '+a+' )';
 if(c==='modEq'||c==='coprime'||c==='dvd')return arithmeticTransport(a,dir,false,depth,tree);
 if(c==='notLe')return dir==='to'?'(Nat.lt_of_not_ge '+a+')':'(Nat.not_le_of_lt '+a+')';
 if(c==='notLt')return dir==='to'?'(Nat.le_of_not_gt '+a+')':'(Nat.not_lt_of_ge '+a+')';
 if(c==='true')throw Error('True conversion not supported');
 const rev=dir==='to'?'from':'to';
 if(c[0]==='not')return '(fun '+v+' => '+a+' '+conv(c[1],v,rev,depth+1,tree[1])+')';
 if(c[0]==='imp')return '(fun '+v+' => '+conv(c[2],a+' '+conv(c[1],v,rev,depth+1,tree[1]),dir,depth+1,tree[2])+')';
 if(c[0]==='and')return '(And.intro '+conv(c[1],a+'.1',dir,depth+1,tree[1])+' '+conv(c[2],a+'.2',dir,depth+1,tree[2])+')';
 if(c[0]==='iff')return '(Iff.intro (fun '+v+' => '+conv(c[2],a+'.mp '+conv(c[1],v,rev,depth+1,tree[1]),dir,depth+1,tree[2])+') (fun '+v+' => '+conv(c[1],a+'.mpr '+conv(c[2],v,rev,depth+1,tree[2]),dir,depth+1,tree[1])+'))';
 if(c[0]==='existsNat')return '(match '+a+' with | ⟨'+w+', '+p+'⟩ => ⟨'+w+', '+conv(c[1],p,dir,depth+1,tree[1])+'⟩)';
 if(c[0]==='forallNat')return '(fun '+w+' => '+conv(c[1],a+' '+w,dir,depth+1,tree[1])+')';
 if(c[0]==='or')return '(Or.elim '+a+' (fun '+v+' => Or.inl '+conv(c[1],v,dir,depth+1,tree[1])+') (fun '+p+' => Or.inr '+conv(c[2],p,dir,depth+1,tree[2])+'))';
 throw Error('Unsupported conversion '+JSON.stringify(c))
}
const known=new Map([...json('pa.json'),...helpers].map(([id,f,p])=>[JSON.stringify(f),{id,p}]))
for(const [name,[type,[binders,[args,[ast,[conversion,[bridges,signature]]]]]]] of candidates){
 if(named.get(name)!==1||covered.has(name)||['Nat.choose_add_le_add_one_pow','Nat.choose_le_sub_pow','Nat.IsStrongDvdSequence.id','__excluded_no_source__'].includes(name))continue
 const n=args.length
 let task,host,pickedArgs
 try{task=translation(ast).task;let shape=ast;for(let i=0;i<args.length;i++)shape=shape[1];const ps=[];for(let i=0;i<bridges.length;i++){ps.push(shape[1]);shape=shape[2]}host=conv(conversion,'certificate','from',0,shape);pickedArgs=args.concat(bridges.map(([c,e],i)=>conv(c,e,'to',0,ps[i])))}catch{continue}
 let proof;const exact=known.get(JSON.stringify(task[1]))
 if(exact)proof=exact.p
 else{budget=0;uniqueDepth=0;libraryDepth=0;dneDepth=0;activeArity=0;activeGraphs=[];proof=search(0,[],task[1])}
 if(!proof)continue
 let normalizedType=null;try{normalizedType=cleanSignature(signature)}catch{}
 accepted.push({name,type,binders,args:pickedArgs,ast,conversion,host,task,proof,normalizedType,template:exact?.id??null,id:'struct_'+sha(line(task)).slice(0,16)})
}
accepted.sort((a,b)=>Number(b.args.some(t=>t.includes('SubgraphSupport.')))-Number(a.args.some(t=>t.includes('SubgraphSupport.'))))
writeFileSync(here('.work/nat-bit14/plans-testbit.json'),JSON.stringify(accepted,null,2)+'\n')
console.log('elapsed_ms',Math.round(performance.now()-started));console.log(accepted.length,'candidate matches in authoritative Mathlib inventory;',new Set(accepted.map(r=>r.id)).size,'distinct PA targets',rejected)











