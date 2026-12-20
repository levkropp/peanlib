// Compile an optional Lean comparison, independently checked by Lean.
// The first file imports only stock Lean. The second assigns each result
// the exact elaborated type of a pinned source declaration in the kernel.
import assert from 'node:assert/strict'
import {read,sha} from '../tools/environment.mjs'
import {receipt,paths} from '../tools/records.mjs'

const graphFns={
  choose:['chooseNat','nChooseIff','factorial_total'],
  fib:['fibNat','nFibIff','fib_total'],
  pred:['Nat.pred','npredIff'],
  clog:['ceilLog','nClogIff','power_total'],log:['floorLog','nLogIff','power_total'],
  sqrt:['Nat.sqrt','nSqrtIff'],log2:['Nat.log2','nLog2Iff','power_total'],
  pow:['^','nPowerIff','power_total'],factorial:['facNat','nFactorialIff','factorial_total'],
  gcd:['Nat.gcd','nGcdIff'],lcm:['Nat.lcm','nLcmIff'],div:['/','ndivIff'],mod:['%','nmodIff'],dist:['delta','distIff'],sub:['-','nsubIff'],min:['min','nminIff'],max:['max','nmaxIff']
}
const infix=(sym,x,y)=>'('+x+' '+sym+' '+y+')'
function call(f,args){
  if(['+','*','^','/','%','-','=','≤','<','∣','→','↔','∧','∨'].includes(f))return infix(f,...args)
  return '('+[f,...args].join(' ')+')'
}
function proofTerm(tree,env=[],aux=[]){
  const [op,...args]=tree
  if(op==='v'){assert.ok(env[args[0]]);return [env[args[0]],env[args[0]]]}
  if(op==='num')return [args[0],args[0]]
  const pairs=args.map(a=>proofTerm(a,env,aux))
  const actual=pairs.map(p=>p[0]),bound=pairs.map(p=>p[1])
  if(['s','+','*'].includes(op)){
    const f=op==='s'?'Nat.succ':op
    return [call(f,actual),call(f,bound)]
  }
  assert.ok(Object.hasOwn(graphFns,op),'A comparison lemma is required for '+op)
  const [f,name,support]=graphFns[op]
  const lemma=support?name+' '+resultNs(support)+'.exportedNegative':name
  const result=call(f,actual),z='g'+aux.length
  aux.push({result,z,at:call(lemma,[...actual,result]),atVar:call(lemma,[...bound,z])})
  return [result,z]
}

function proposition(t,env=[]){
  const [op,...args]=t
  if(op==='all'||op==='ex'){
    const x='a'+env.length
    const [body,pr]=proposition(args[0],[x,...env])
    const all=op==='all'
    return ['('+(all?'∀ ':'∃ ')+x+' : Nat, '+body+')',call(all?"forall_congr'":'nExistsIff',['(fun '+(pr.includes(x)?x:'_')+' : Nat => '+pr+')'])]
  }
  if(op==='true')return ['True','nTrueIff']
  if(op==='bot')return ['False','Iff.rfl']
  if(op==='not'){
    const [p,pr]=proposition(args[0],env)
    return ['(¬ '+p+')',call('imp_congr',[pr,'Iff.rfl'])]
  }
  const logic={imp:['→','imp_congr'],iff:['↔','nBiIff'],and:['∧','nAndIff'],or:['∨','nOrIff']}
  if(Object.hasOwn(logic,op)){
    const [a,x]=proposition(args[0],env),[b,y]=proposition(args[1],env)
    return [infix(logic[op][0],a,b),call(logic[op][1],[x,y])]
  }
  const prim={'=':['=',null],le:['≤','nleIff'],lt:['<','nltIff'],dvd:['∣','nDvdIff'],modEq:['sameMod','nModEqIff'],even:['twiceNat','nEvenIff'],
    coprime:['Nat.Coprime','nCoprimeIff']}
  assert.ok(Object.hasOwn(prim,op),'Unsupported comparison relation '+op)
  const [rel,proof]=prim[op],aux=[]
  const actual=args.map(arg=>proofTerm(arg,env,aux)[0])
  const result=call(rel,actual),base=proof?call(proof,actual):'Iff.rfl'
  if(!aux.length)return [result,base]
  const inst=call('source',[...aux.map(x=>x.result),...aux.map(x=>'('+x.at+'.mpr rfl)')])
  const rev=aux.map(x=>x.z).concat(aux.map(x=>'h'+x.z)).join(' ')
  // Substitution proceeds in graph dependency order. A proof involving
  // max or min under subtraction really checks the dependent graph too.
  const body=['(by','    constructor','    · intro source','      exact '+base+'.mp '+inst,
    '    · intro source '+rev,
    ...aux.map(({z,atVar})=>'      have e'+z+' := '+atVar+'.mp h'+z),
    ...aux.map(({z})=>'      subst '+z),
    '      exact '+base+'.mpr source)'].join('\n')
  return [result,body]
}

const marker='\nnamespace Replay\n'
const resultNs=id=>'Peanlib.Checked.'+id
export function replayParts(id,src=read(paths(id).replay)){
  paths(id)
  const i=src.indexOf(marker)
  assert.ok(i>0)
  const prelude=src.slice(0,i)
  const cert=src.slice(i).replaceAll(/^namespace Replay$/gm,'namespace '+resultNs(id))
    .replaceAll(/^end Replay$/gm,'end '+resultNs(id))
  assert.ok(!/^namespace Replay$|^end Replay$/m.test(cert))
  return {prelude,cert}
}

export function bridge(target,id){
  const {task,replay}=paths(id)
  const r=receipt(id),src=read(replay)
  assert.equal(r.sha256.task,target.sha256)
  assert.equal(sha(read(task)),target.sha256)
  assert.match(target.name,/^[A-Za-z_][A-Za-z0-9_.'₀-₉]*$/u)
  const {prelude,cert}=replayParts(id,src)
  const [statement,proof]=proposition(target.ast)
  const [_,negative]=src.match(/^theorem exportedNegative :\n    (.+) :=$/m)
  const code=`namespace ${resultNs(id)}
open Peanlib.Compare

theorem equivalent :
    ${negative} ↔
    ${statement} :=
  ${proof}

theorem original : ${statement} :=
  equivalent.mp exportedNegative

open Lean in
run_cmd do
  for n in [\`\`equivalent, \`\`original] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"

end ${resultNs(id)}
`
  const needs=[...new Set(target.requires.map(k=>graphFns[k]?.[2]).filter(Boolean))]
  return {id,needs,name:target.name,module:'Mathlib.'+target.path.replaceAll('/','.'),prelude,cert,code,statement,task:r.sha256.task,replay:r.sha256.replay}
}

// Every non-primitive recursion needs its own proved totality. Include
// each auxiliary replay once, outside the count of original signatures.
export function auxiliaryProofs(rows){
  const ids=new Set(rows.map(r=>r.id))
  const dependencies=[...new Set(rows.flatMap(r=>r.needs??[]))].sort()
  return dependencies.filter(id=>!ids.has(id)).map(id=>{
    const evidence=receipt(id)
    return {id,auxiliary:true,evidence,...replayParts(id),
      task:evidence.sha256.task,replay:evidence.sha256.replay}
  })
}

export function comparisonLemmas(){
  return read('survey/Graphs.lean').replace(/^import .+$/gm,'')
    .replace('end Peanlib.Compare',read('survey/Numbers.lean.inc')+'\n'+read('survey/Recurrence.lean.inc')+'\n'+
      read('survey/Roots.lean.inc')+'\n'+read('survey/Logarithms.lean.inc')+'\n'+
      read('survey/Fibonacci.lean.inc')+'\n'+read('survey/Choose.lean.inc')+'\n'+
      read('survey/Bounded.lean.inc')+'\nend Peanlib.Compare')
}

export function pureModule(rows){
  assert.ok(rows.length)
  const longest=rows.map(r=>r.prelude).sort((a,b)=>b.length-a.length)[0]
  for(const {prelude} of rows)assert.ok(longest.startsWith(prelude.trimEnd()))
  const graphs=comparisonLemmas()
  return longest+'\n'+graphs+'\n'+rows.map(({cert,code})=>cert+'\n'+(code??'')).join('\n')
}

// Private Lean names contain a numeric component. Quoted dot notation
// would look up a different name. Preserve the exact constructor sequence.
export function sourceName(name){
  assert.match(name,/^[A-Za-z_][A-Za-z0-9_.'₀-₉]*$/u)
  if(!/\.\d+\.|[₀-₉]/u.test(name))return '``'+name
  return name.split('.').reduce((p,s)=>/^\d+$/.test(s)?
    '(Lean.Name.mkNum '+p+' '+s+')':'(Lean.Name.mkStr '+p+' '+JSON.stringify(s)+')',
    'Lean.Name.anonymous')
}

export function mathlibModule(rows,base){
  const imports=[...new Set(rows.map(r=>r.module))].sort()
  const pairs=rows.map(({name,id})=>'    ('+sourceName(name)+', ``'+resultNs(id)+'.original, `Peanlib.AsMathlib.'+id+')')
  return `import ${base}
${imports.map(m=>'import '+m).join('\n')}

-- There is no invocation of a Mathlib proof. Assign a constant built
-- before importing Mathlib to the original type, even for implicit binders.
set_option Elab.async false
open Lean in
run_cmd do
  let pairs : List (Name × Name × Name) := [
${pairs.join(',\n')}]
  let mut count := 0
  for (source, proof, aliasName) in pairs do
    let env ← getEnv
    let some (.thmInfo t) := env.find? source | throwError "not a theorem: {source}"
    let some (.thmInfo p) := env.find? proof | throwError "missing Peanlib theorem: {proof}"
    unless t.levelParams.isEmpty && p.levelParams.isEmpty do throwError "unexpected universe parameters"
    Elab.Command.liftCoreM <| addDecl (.thmDecl { name := aliasName, levelParams := [], type := t.type, value := mkConst proof })
    let deps ← collectAxioms aliasName
    unless deps.isEmpty do throwError "unexpected axioms in {aliasName} = {deps}"
    count := count + 1
  IO.println s!"Kernel checked {count} original Mathlib signatures with zero axioms."
`
}
