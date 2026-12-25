// Reusable signed pair and rational graphs. All formulas are primitive PA
// abbreviations; proof recipes were produced by the independently verified
// signed_tasks.py generator. The recipes are not a trusted checker.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {v,eq,add,mul,s,le,and,all,ex,gen,induct,obtain,spec,subst,congr,lemma,lower,entries} from './calculus.mjs'

export const signedNormal=(p,n)=>eq(mul(p,n),0)
export const signedEq=(p,n,q,m)=>eq(add(p,m),add(n,q))
export const signedLe=(p,n,q,m)=>le(add(p,m),add(n,q))
export const signedNormalize=(a,b,p,n)=>and(signedNormal(p,n),signedEq(a,b,p,n))
export const signedAdd=(a,b,p,n,q,m)=>signedNormalize(add(a,p),add(b,n),q,m)
export const signedMul=(a,b,p,n,q,m)=>signedNormalize(add(mul(a,p),mul(b,n)),add(mul(b,p),mul(a,n)),q,m)
export const signedNeg=(a,b,p,n)=>signedNormalize(b,a,p,n)
export const signedAbs=(p,n,a)=>and(signedNormal(p,n),eq(add(p,n),a))
// d,e are denominator offsets. Their actual denominators are d+1,e+1.
export const rationalEq=(p,n,d,q,m,e)=>eq(add(mul(p,s(e)),mul(m,s(d))),add(mul(n,s(e)),mul(q,s(d))))
export const rationalLe=(p,n,d,q,m,e)=>le(add(mul(p,s(e)),mul(m,s(d))),add(mul(n,s(e)),mul(q,s(d))))
export const signedPatterns=[
  ['signed_normal','positive negative',signedNormal],
  ['signed_eq','leftPositive leftNegative rightPositive rightNegative',signedEq],
  ['signed_le','leftPositive leftNegative rightPositive rightNegative',signedLe],
  ['signed_normalize','rawPositive rawNegative positive negative',signedNormalize],
  ['signed_add','leftPositive leftNegative rightPositive rightNegative outPositive outNegative',signedAdd],
  ['signed_mul','leftPositive leftNegative rightPositive rightNegative outPositive outNegative',signedMul],
  ['signed_neg','positive negative outPositive outNegative',signedNeg],
  ['signed_abs','positive negative magnitude',signedAbs],
  ['rational_eq','leftPositive leftNegative leftDenOffset rightPositive rightNegative rightDenOffset',rationalEq],
  ['rational_le','leftPositive leftNegative leftDenOffset rightPositive rightNegative rightDenOffset',rationalLe]
]

const recipes=JSON.parse(readFileSync(new URL('./signed-recipes.json',import.meta.url),'utf8'))
const byName=new Map(recipes.map(r=>[r.name,r]))
const seen=new Set(),active=new Set()
const references=(d,refs=new Set())=>{
 if(Array.isArray(d)){
   if(d[0]==='use')refs.add(d[1])
   else for(const a of d)references(a,refs)
 }
 return refs
}
let nextBinder=0
// Decode de Bruijn recipes to the repository's ordinary named-binder notation.
// This makes local lemma applications and specializations capture-avoiding.
function reify(t,ctx){
 if(!Array.isArray(t))return t
 const [op,...xs]=t
 if(op==='v'){assert.ok(ctx[xs[0]]);return ctx[xs[0]]}
 if(['all','ex','gen'].includes(op)){
   const x=v('bound'+nextBinder++)
   return {all,ex,gen}[op](x,reify(xs[0],[x,...ctx]))
 }
 if(op==='induct'){
   const x=v('ind'+nextBinder++)
   return induct(x,reify(xs[0],ctx),reify(xs[1],[x,...ctx]))
 }
 if(op==='obtain'){
   const x=v('witness'+nextBinder++)
   return obtain(x,reify(xs[0],[x,...ctx]),reify(xs[1],ctx),reify(xs[2],[x,...ctx]))
 }
 if(op==='spec'){
   const x=v('spec'+nextBinder++)
   return spec(x,reify(xs[0],[x,...ctx]),reify(xs[1],ctx),reify(xs[2],ctx))
 }
 if(op==='congr'||op==='subst'){
   const x=v('motive'+nextBinder++)
   return {congr,subst}[op](x,reify(xs[0],[x,...ctx]),...xs.slice(1).map(q=>reify(q,ctx)))
 }
 return t.map(x=>reify(x,ctx))
}
function register(name){
 if(seen.has(name))return
 assert.ok(!active.has(name),'cyclic signed recipe')
 active.add(name)
 const row=byName.get(name)
 for(const dep of references(row.script))if(byName.has(dep))register(dep)
 let formula=row.formula,script=row.script
 const xs=[]
 for(const param of row.parameters){
  assert.equal(formula[0],'all',name)
  assert.equal(script[0],'gen',name)
  xs.push(v(param));formula=formula[1];script=script[1]
 }
 assert.notEqual(formula[0],'all',name)
 const ctx=[...xs].reverse(),hs=[]
 while(formula[0]==='imp'&&script?.[0]==='intro'){
   hs.push(reify(formula[1],ctx));formula=formula[2];script=script[1]
 }
 lemma(name,xs,hs,reify(formula,ctx),reify(script,ctx))
 assert.deepEqual(entries.get(name).formula,row.formula,name+' formula drift')
 assert.deepEqual(entries.get(name).script,row.script,name+' proof drift')
 seen.add(name);active.delete(name)
}
for(const row of recipes)register(row.name)
