// Source-only proof-generator transformation. Each assumed arithmetic formula
// becomes an explicit PA implication premise. No proof or checker trust change.
import {entries,request} from '../tools/calculus.mjs'
import assert from 'node:assert/strict'
const refs=(x,out=new Set())=>{
 if(Array.isArray(x)){if(x[0]==='use')out.add(x[1]);else for(const t of x)refs(t,out)}return out
}
const head=(f,n,op,body)=>n===0?body(f):[op,head(f[1],n-1,op,body)]
function shift(t,k,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return ['v',t[1]>=depth?t[1]+k:t[1]]
 if(t[0]==='all'||t[0]==='ex')return [t[0],shift(t[1],k,depth+1)]
 return t.map(x=>shift(x,k,depth))
}
function subst0(t,term,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v'){
  const i=t[1];return i===depth?shift(term,depth):['v',i>depth?i-1:i]
 }
 if(t[0]==='all'||t[0]==='ex')return [t[0],subst0(t[1],term,depth+1)]
 return t.map(x=>subst0(x,term,depth))
}
const addImps=(f,forms)=>forms.reduceRight((r,h)=>['imp',h,r],f)
const addIntros=(s,count)=>{for(let i=0;i<count;i++)s=['intro',s];return s}
const specialize=(formula,proof,terms)=>{
 let f=formula,d=proof
 for(const term of terms){
  assert.equal(f[0],'all')
  d=['spec',f[1],term,d];f=subst0(f[1],term)
 }
 return {f,d}
}
const condName=n=>'conditional_'+n
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
function project(f,want,d='hyp'){
 if(equal(f,want))return d
 if(f[0]!=='and')return null
 return project(f[1],want,['left',f[2],d])??project(f[2],want,['right',f[1],d])
}
export function conditionalRequest(target,assumptionNames,bundleSources=[]){
 const original=request(target),all=new Map(original[2][0]==='library'?original[2][1].map(r=>[r[0],r]):[])
 const originalTarget=entries.get(target);all.set(target,[target,originalTarget.formula,originalTarget.script])
 const assumptions=new Map(assumptionNames.map(n=>{assert.ok(entries.get(n),n);return [n,entries.get(n).formula]}))
 const rowBundle=new Map(assumptionNames.map(n=>[n,n]))
 for(const b of bundleSources){assert.ok(!assumptions.has(b.name));assumptions.set(b.name,b.formula);for(const k of b.members){assert.ok(entries.has(k),k);assert.ok(project(b.formula,entries.get(k).formula),'missing actual formula projection '+k);assert.ok(!rowBundle.has(k));rowBundle.set(k,b.name)}}
 const keys=[...assumptions.keys()], memo=new Map(),active=new Set()
 function needs(n){
  if(rowBundle.has(n))return [rowBundle.get(n)]
  if(!all.has(n))return []
  if(memo.has(n))return memo.get(n)
  assert.ok(!active.has(n),'cyclic '+n);active.add(n)
  const used=new Set([...refs(all.get(n)[2])].flatMap(needs));const yes=keys.filter(a=>used.has(a));active.delete(n);memo.set(n,yes);return yes
 }
 const transform=x=>{
  if(!Array.isArray(x))return x
  if(x[0]==='use'&&needs(x[1]).length){
   let d=['use',condName(x[1])]
   for(const a of needs(x[1]))d=['mp',assumptions.get(a),d,'hyp']
   return specialize(entries.get(x[1]).formula,d,x.slice(2)).d
  }
  return x.map(transform)
 }
 const rows=[],seen=new Set()
 function visit(n){
  if(seen.has(n)||!all.has(n))return
  seen.add(n)
  const [name,formula,script]=all.get(n),entry=entries.get(n),params=entry.xs.length
  if(rowBundle.has(n)){
    const f=assumptions.get(rowBundle.get(n));const pf=project(f,formula);assert.ok(pf);
    rows.push([condName(name),addImps(formula,[f]),addIntros(pf,1)])
    return
  }
  for(const r of refs(script))visit(r)
  if(!needs(n).length){rows.push([name,formula,script]);return}
  const needed=needs(n).map(a=>assumptions.get(a));const pf=addIntros(transform(script),needed.length)
  rows.push([condName(name),addImps(formula,needed),pf])
 }
 visit(target)
 const last=rows.pop();assert.equal(last[0],needs(target).length?condName(target):target)
 return ['pa',last[1],rows.length?['library',rows,last[2]]:last[2]]
}
