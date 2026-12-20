'use strict'
// Generated from tools/parse.mjs and tools/specialize.mjs.
globalThis.PeanlibTerms=(()=>{
// Reject lexemes such as 1e0 or 1.0000000000000001 before a rounded
// Number could reach an immutable PA goal or a proof trial. Requires Node 22+.
function parse(text){
  return JSON.parse(text,function(key,value,info){
    if(Array.isArray(this)&&typeof value==='number'&&
      (!Number.isSafeInteger(value)||value<0||info?.source!==String(value)))
      throw Error('Expected decimal digits for a nonnegative safe integer')
    return value
  })
}
// Pure capture-avoiding specialization shared by the offline UI and CLI.
function ensure(ok,message){if(!ok)throw Error(message)}
function substitute(f,t,depth=0){
  if(!Array.isArray(f))return f
  if(f[0]==='v'){
    const i=f[1]
    if(i===depth)return lift(t,depth)
    return ['v',i>depth?i-1:i]
  }
  return f.map((x,i)=>i===0?x:substitute(x,t,depth+Number(['all','ex','ind'].includes(f[0]))))
}
function lift(t,depth){
  if(!Array.isArray(t))return t
  if(t[0]==='v')return ['v',t[1]+depth]
  return t.map((v,i)=>i===0?v:lift(v,depth))
}
function term(t){
  if(typeof t==='number')return Number.isSafeInteger(t)&&t>=0&&t<=255
  if(!Array.isArray(t))return false
  const [op,...args]=t
  if(op==='v')return args.length===1&&Number.isSafeInteger(args[0])&&args[0]>=0
  return (op==='s'?args.length===1:['+','*','pair'].includes(op)&&args.length===2)&&args.every(term)
}
function closed(f,depth=0){
  if(!Array.isArray(f))return true
  if(f[0]==='v')return f[1]<depth
  return f.slice(1).every(x=>closed(x,depth+Number(['all','ex','ind'].includes(f[0]))))
}
function specialize(rows,name,terms){
  const row=rows.find(x=>x[0]===name)
  ensure(row,'Unknown PA lemma '+name)
  ensure(Array.isArray(terms)&&terms.every(term),'Expected an array of Peanis number terms')
  let formula=row[1]
  for(const t of terms){
    ensure(formula[0]==='all','Too many number arguments')
    formula=substitute(formula[1],t)
  }
  return {theory:'pa',formula,closed:closed(formula),proof:['use',name,...terms]}
}
function expand(definitions,name,terms){
  const pattern=definitions.find(d=>d.name===name)
  ensure(pattern,'Unknown PA predicate '+name)
  ensure(Array.isArray(terms)&&terms.length===pattern.parameters.length,'Expected arguments '+pattern.parameters.join(' '))
  const template=pattern.parameters.reduce(f=>['all',f],pattern.formula)
  const {theory,formula,closed}=specialize([[name,template]],name,terms)
  return {theory,formula,closed}
}
return {parse,specialize,expand}
})()
