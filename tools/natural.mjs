// Recover a standard Nat statement only when a general, axiom-free
// interpretation theorem applies. Generated syntax is untrusted. Lean must
// reduce its encoding to the exact Peanis target and check the displayed type.
import {read,sha} from './environment.mjs'

const syntax=(op,...args)=>'(.'+[op,...args].join(' ')+')'
const infix=(x,op,y)=>'('+x+' '+op+' '+y+')'
const object=(code,type,bounded=true)=>({code,type,bounded})
const is=(x,k,n)=>Array.isArray(x)&&x[0]===k&&x.length===n
function term(t,ctx,shift=0){
  if(Number.isSafeInteger(t)&&t>=0&&t<=255)return object('(literal '+t+')',String(t))
  if(is(t,'v',2)&&Number.isSafeInteger(t[1])&&t[1]>=shift&&t[1]-shift<ctx.length)
    return object(syntax('var',t[1]-shift),ctx[t[1]-shift])
  if(is(t,'s',2)){
    const x=term(t[1],ctx,shift)
    return x&&object(syntax('succ',x.code),'(Nat.succ '+x.type+')')
  }
  if(!Array.isArray(t)||t.length!==3||!['+','*','pair'].includes(t[0]))return
  const x=term(t[1],ctx,shift),y=term(t[2],ctx,shift)
  if(!x||!y)return
  if(t[0]==='pair')
    return object('(pairing '+x.code+' '+y.code+')','(pairNat '+x.type+' '+y.type+')')
  return object(syntax(t[0]==='+'?'add':'mul',x.code,y.code),infix(x.type,t[0],y.type))
}

const binary={imp:['imp','→'],and:['conj','∧'],iff:['iff','↔']}
function statement(f,ctx){
  if(f==='bot')return object('.bot','False')
  if(!Array.isArray(f))return
  const [tag,a,b]=f
  if(is(f,'not',2))return statement(['imp',a,'bot'],ctx)
  if(is(f,'within',4))return statement(['and',['le',a,['+',b,f[3]]],['le',b,['+',a,f[3]]]],ctx)
  if(f.length===3&&['=','le','lt'].includes(tag)){
    const x=term(a,ctx),y=term(b,ctx)
    if(!x||!y)return
    return object(syntax(tag==='='?'eq':tag,x.code,y.code),
      infix(x.type,tag==='le'?'≤':tag==='lt'?'<':'=',y.type))
  }
  if(f.length===3&&typeof tag==='string'&&Object.hasOwn(binary,tag)){
    const [op,sym]=binary[tag]
    const x=statement(a,ctx),y=statement(b,ctx)
    if(x&&y)return object(syntax(op,x.code,y.code),infix(x.type,sym,y.type),x.bounded&&y.bounded)
    return
  }
  const all=tag==='all'
  if((!all&&tag!=='ex')||f.length!==2)return
  const k='n'+ctx.length,next=[k,...ctx]
  const bind='('+(all?'∀ ':'∃ ')+k+' : Nat, '
  // The bound cannot depend on the candidate quantified here. Drop the
  // innermost index and rebuild the term in the outer environment.
  // In ∃ k, t(k) = n, one side must be independent of k. The general
  // small-witness theorem justifies checking only k ≤ n, in either order.
  if(!all&&is(a,'=',3)){
    for(const reversed of [false,true]){
      const t=term(a[reversed?2:1],next),u=term(a[reversed?1:2],ctx,1)
      if(t&&u){
        const body=reversed?infix(u.type,'=',t.type):infix(t.type,'=',u.type)
        return object(syntax('solve',String(reversed),t.code,u.code),bind+body+')')
      }
    }
    return
  }
  if(is(a,all?'imp':'and',3)){
    const guard=a[1]
    if((is(guard,'lt',3)||is(guard,'le',3))&&is(guard[1],'v',2)&&guard[1][1]===0){
      const bound=term(guard[2],ctx,1)
      const body=bound&&statement(a[2],next),strict=guard[0]==='lt'
      if(bound&&(!body||(!all&&!body.bounded)))return
      if(bound&&body){
        const rel=infix(k,strict?'<':'≤',bound.type)
        return object(syntax(all?'every':'some',strict?'.strict':'.inclusive',bound.code,body.code),
          bind+infix(rel,all?'→':'∧',body.type)+')',body.bounded)
      }
    }
  }
  if(all){
    const body=statement(a,next)
    if(body)return object(syntax('all',body.code),bind+body.type+')',false)
  }
}

export const generalArithmetic=['termBound','smallWitness','Sentence.test','Sentence.correct','Sentence.fromPA']
  .map(n=>'Peanlib.Arithmetic.'+n)

export function arithmeticFor(formula,namespace='Replay'){
  const view=statement(formula,[])
  if(!view)return null
  if(!/^(Replay|Peanlib\.Checked\.[a-z][a-z0-9_]*)$/.test(namespace))throw Error('Invalid arithmetic namespace')
  const declarations=['arithmeticEncoding','arithmeticEquivalent','arithmetic'].map(n=>namespace+'.'+n)
  const code=`namespace ${namespace}
open Peanlib.Arithmetic

section
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def arithmeticForm : Sentence :=
  ${view.code}

theorem arithmeticEncoding : arithmeticForm.encode = target := rfl

theorem arithmeticEquivalent : Peanis.Holds closed target ↔
    ${view.type} :=
  arithmeticForm.correct rfl closed

theorem arithmetic :
    ${view.type} :=
  arithmeticForm.fromPA rfl verified closed

end
end ${namespace}
`
  return {code,declarations,statement:view.type,bounded:view.bounded}
}

export function arithmeticSource(task){
  const info=arithmeticFor(task[1])
  if(!info)return null
  const {code,statement,bounded,declarations}=info
  const zeroAxiomDeclarations=[...generalArithmetic,...declarations]
  const src='import Replay\n\n'+read('tools/Arithmetic.lean.inc')+'\n'+code+'\n'+
    zeroAxiomDeclarations.map(n=>'#print axioms '+n+'\n').join('')
  return {src,report:{file:'Arithmetic.lean',statement,bounded,zeroAxiomDeclarations,
    sha256:sha(src),premises:[]}}
}
