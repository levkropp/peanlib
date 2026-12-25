// Translate a scanner tree, never a Lean proof. Every relation denotes a PA
// formula. The result of each nonprimitive operation gets a fresh variable
// local to the atom where it occurs. No assumption escapes a negation or
// crosses an implication. Totality and functionality require separate proofs.
import assert from 'node:assert/strict'
import {v,s,add,mul,eq,le,lt,imp,neg,and,ex,all,every,impl,lower} from '../../tools/calculus.mjs'
import {either} from '../../tools/sequence.mjs'
import {graphs as baseGraphs,predicates} from '../../tools/graphs.mjs'
import {valuation,strip} from '../nat-valuation10/valuation-helpers-next.mjs'
import {factorization} from '../nat-factorization11/factorization-helpers.mjs'
import {minFac} from '../nat-minfac12/minfac-helpers.mjs'
import {primeCounting,primeCountingBelow} from '../nat-roots13/count-helpers.mjs'
import {SZ} from './size-helpers.mjs'
import {lowerBits} from './lower-bits-size.mjs'
const graphs={...baseGraphs,valuation,strip,factorization,minFac,primeCounting,primeCountingBelow,sizeGraph:SZ}

function numeral(digits){
  assert.match(digits,/^(0|[1-9][0-9]*)$/)
  if(digits.length<=3&&Number(digits)<=255)return Number(digits)
  // Avoid Peanis's surface literal limit without converting to a JS float.
  const split=Math.floor(digits.length/2)
  const a=numeral(digits.slice(0,split)),b=numeral(digits.slice(split).replace(/^0+(?=.)/,''))
  function ten(k){
    if(k===1)return 10
    const i=Math.floor(k/2)
    return mul(ten(i),ten(k-i))
  }
  return add(mul(a,ten(digits.length-split)),b)
}

const op=(d,k)=>Object.hasOwn(d,k)?d[k]:null
export function translation(ast){
  let next=0
  const required=new Set()
  function term(t,env,bindings){
    assert.ok(Array.isArray(t))
    const [tag,...args]=t
    if(tag==='v'){
      assert.ok(args.length===1&&Number.isSafeInteger(args[0])&&args[0]>=0&&args[0]<env.length)
      return env[args[0]]
    }
    if(tag==='num'){
      assert.equal(args.length,1)
      return numeral(args[0])
    }
    const direct=op({s,'+':add,'*':mul},tag)
    const xs=args.map(a=>term(a,env,bindings))
    if(direct){assert.equal(direct.length,xs.length);return direct(...xs)}
    const graph=op(graphs,tag)
    assert.ok(graph,'No graph for '+tag)
    assert.equal(graph.length,xs.length+1,tag)
    const z=v(tag+(++next))
    bindings.push([z,graph(...xs,z)])
    required.add(tag)
    return z
  }
  function formula(t,env){
    assert.ok(Array.isArray(t))
    const [tag,...args]=t
    if(tag==='true'||tag==='bot'){
      assert.equal(args.length,0)
      return tag==='bot'?'bot':imp('bot','bot')
    }
    if(tag==='all'||tag==='ex'){
      assert.equal(args.length,1)
      const x=v('n'+env.length)
      return (tag==='all'?all:ex)(x,formula(args[0],[x,...env]))
    }
    const connective=op({imp,and,not:neg,or:either,iff:(a,b)=>['iff',a,b]},tag)
    if(connective){
      assert.equal(args.length,connective.length)
      return connective(...args.map(a=>formula(a,env)))
    }
    const rel=op({'=':eq,le,lt,...predicates},tag)
    assert.ok(rel,'No predicate for '+tag)
    assert.equal(rel.length,args.length)
    const bindings=[]
    const atom=rel(...args.map(a=>term(a,env,bindings)))
    if(op(predicates,tag))required.add(tag)
    return every(bindings.map(([x])=>x),impl(...bindings.map(([,p])=>p),atom))
  }
  const goal=lower(formula(lowerBits(ast),[]))
  return {task:['pa',goal,'?'],requires:[...required].sort()}
}


