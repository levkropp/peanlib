// Construct the two implication certificates in tools/Rewriting.lean.inc.
// The only inputs to the leaf rule are specializations of named PA lemmas.
// The checker sees ordinary proof objects without any new primitive.
import assert from 'node:assert/strict'
import {isDeepStrictEqual as equal} from 'node:util'
import {specialize} from './specialize.mjs'
import {pinTask,tree} from './validate.mjs'

const imp=(a,b)=>['imp',a,b], neg=a=>['not',a]
const intro=d=>['intro',d], app=(p,f,x)=>['mp',p,f,x]
const unchanged=p=>({from:p,to:p,forward:intro('hyp'),backward:intro('hyp')})
const tag=(r,from,to)=>({...r,from,to})
const project=(a,b,p,e)=>['dne',intro(app(imp(a,neg(b)),e,intro(intro(app(p,'hyp','hyp')))))]
function leaf([,a,b],e){
  const l=imp(a,b),r=imp(b,a)
  return {from:a,to:b,forward:project(l,r,l,e),backward:project(l,r,r,e)}
}
const reverse=r=>({from:r.to,to:r.from,forward:r.backward,backward:r.forward})
const arrow=(a,b,c,g,f)=>intro(intro(app(c,f,app(a,'hyp',app(b,g,'hyp')))))
function implication(r,s){
  return {from:imp(r.from,s.from),to:imp(r.to,s.to),
    forward:arrow(r.from,r.to,s.from,r.backward,s.forward),
    backward:arrow(r.to,r.from,s.to,r.forward,s.backward)}
}
const negative=r=>tag(implication(r,unchanged('bot')),neg(r.from),neg(r.to))
const binary=(op,r,s,t)=>tag(t,[op,r.from,s.from],[op,r.to,s.to])
const conjunction=(r,s)=>binary('and',r,s,negative(implication(r,negative(s))))
const iff=(r,s)=>binary('iff',r,s,conjunction(implication(r,s),implication(s,r)))

// In the body of an existing quantifier, slot zero must stay put.
// Applying spec at the new variable then restores the original indices.
function under(t,keep=1){
  if(!Array.isArray(t))return t
  if(t[0]==='v')return ['v',t[1]<keep?t[1]:t[1]+1]
  const k=keep+Number(['all','ex','ind'].includes(t[0]))
  return t.map((a,i)=>i===0&&typeof a==='string'?a:under(a,k))
}
const gen=(p,f)=>intro(['gen',app(p,f,['spec',under(p),['v',0],'hyp'])])
const universal=r=>({from:['all',r.from],to:['all',r.to],
  forward:gen(r.from,r.forward),backward:gen(r.to,r.backward)})
const existential=r=>tag(negative(universal(negative(r))),['ex',r.from],['ex',r.to])

const unary={not:negative,all:universal,ex:existential}
const pair={imp:implication,and:conjunction,iff}
function inside(rows,f,{name,terms=[],path},index=0,depth=0){
  if(index===path.length){
    // Terms are supplied at the occurrence, including all outer binders.
    for(const t of terms)scope(t,depth)
    const {formula,proof}=specialize(rows,name,terms)
    assert.equal(formula[0],'iff','Specialize a lemma to an unconditional iff')
    const r=leaf(formula,proof)
    if(equal(f,r.from))return r
    if(equal(f,r.to))return reverse(r)
    throw Error('Neither side of '+name+' matches the selected subformula')
  }
  assert.ok(Array.isArray(f),'Reached a formula leaf')
  const [op,a,b]=f,at=path[index]
  const next=t=>inside(rows,t,{name,terms,path},index+1,depth+Number(op==='all'||op==='ex'))
  if(Object.hasOwn(unary,op)&&at===1&&f.length===2)return unary[op](next(a))
  if(Object.hasOwn(pair,op)&&f.length===3){
    if(at===1)return pair[op](next(a),unchanged(b))
    if(at===2)return pair[op](unchanged(a),next(b))
  }
  throw Error('Path must follow formula children of not, imp, and, iff, all or ex')
}

function scope(t,depth){
  if(!Array.isArray(t))return
  if(t[0]==='v')assert.ok(Number.isSafeInteger(t[1])&&t[1]>=0&&t[1]<depth,
    'Rewrite term refers to a variable outside this occurrence')
  for(let i=1;i<t.length;i++)scope(t[i],depth)
}

// Repeated rewrites through iff can duplicate a proof. Count expanded
// nodes before JSON serialization, even when subtrees share references.
function bounded(root){
  let budget=300000
  const pending=[[root,0]]
  while(pending.length){
    const [t,depth]=pending.pop()
    assert.ok(depth<=512&&--budget>=0,'Rewrite expansion exceeds its size limit')
    if(Array.isArray(t))for(const a of t)pending.push([a,depth+1])
  }
}
const fields=(obj,allowed)=>obj&&typeof obj==='object'&&!Array.isArray(obj)&&
  Object.keys(obj).every(k=>allowed.includes(k))
export function rewritePlan(rows,task,plan){
  pinTask(task)
  assert.ok(fields(plan,['steps','proof']),'Use a plan with steps and an optional proof')
  const {steps,proof='?'}=plan
  assert.ok(Array.isArray(steps)&&steps.length>=1&&steps.length<=32,'Use 1 to 32 rewrite steps')
  bounded(task)
  bounded(proof)
  tree(proof)
  assert.ok(typeof proof==='string'||Array.isArray(proof),'Expected a proof field')
  let current=task[1]
  const path=[]
  for(const step of steps){
    assert.ok(fields(step,['path','name','terms'])&&typeof step.name==='string'&&step.name.length&&
      Array.isArray(step.path)&&step.path.length<=64&&step.path.every(i=>i===1||i===2),
      'Use {path,name,terms?} with a path from the goal, at most 64 formula edges')
    const terms=step.terms??[]
    assert.ok(step.terms!==null&&Array.isArray(terms),'Use an array of terms')
    bounded(terms)
    tree(terms)
    const r=inside(rows,current,step)
    assert.ok(equal(r.from,current),'Rewrite changed the source')
    current=r.to
    path.push([current,r.backward])
    bounded(path)
  }
  const apply=d=>path.reduceRight((proof,[p,convert])=>app(p,convert,proof),d)
  const draft=structuredClone(task)
  if(proof[0]==='library'){
    assert.ok(proof.length===3&&Array.isArray(proof[1]),'Expected a local library and proof')
    draft[2]=['library',proof[1],apply(proof[2])]
  }else draft[2]=apply(proof)
  bounded(draft)
  return {obligation:current,draft,preview:!Object.hasOwn(plan,'proof')}
}
