// Compile an optional Lean comparison, independently checked by Lean.
// The first file imports only stock Lean. The second assigns each result
// the exact elaborated type of a pinned source declaration in the kernel.
import assert from 'node:assert/strict'
import {read,sha} from '../../tools/environment.mjs'
import {receipt,paths} from '../../tools/records.mjs'

const minSupport=['scope_minfac_search','scope_minfac_unique','scope_minfac_total']
const ippOrdSupport=['scope_ipp_ordcompl_bound']
const countSupport=['scope_prime_count_total','scope_prime_count_unique']
const graphFns={
  primeCounting:['countLE','nPrimeLEIff',countSupport],
  primeCountingBelow:['countBelow','nPrimeBelowIff',countSupport],
  minFac:['Peanlib.ScopeListSum.cleanMinFac','Peanlib.ScopeListSum.nMinFacIff',minSupport],
  factorization:['Peanlib.ValuationView.scalarFactor','Peanlib.ValuationView.nScalarFactorIff','power_total'],
  valuation:['Peanlib.ValuationView.padicValNat','Peanlib.ValuationView.nValIff','power_total'],
  strip:['Peanlib.ValuationView.divMaxPow','Peanlib.ValuationView.nStripIff','power_total'],
  multichoose:['multiNat','nMultiIff','factorial_total'],
  centralBinom:['centralNat','nCentralIff','factorial_total'],
  ascFactorial:['ascend','nAscIff','factorial_total'],
  descFactorial:['descend','nDescIff','factorial_total'],
  totient:['phiNat','nTotientIff','totient_total'],
  choose:['chooseNat','nChooseIff','factorial_total'],
  fib:['fibNat','nFibIff','fib_total'],
  pred:['Nat.pred','npredIff'],
  clog:['ceilLog','nClogIff','power_total'],log:['floorLog','nLogIff','power_total'],
  sqrt:['Nat.sqrt','nSqrtIff'],log2:['Nat.log2','nLog2Iff','power_total'],
  pow:['Nat.pow','nPowerIff','power_total'],factorial:['facNat','nFactorialIff','factorial_total'],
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
  const lemma=Array.isArray(support)?name+' '+support.slice(0,support===countSupport?1:2).map(id=>resultNs(id)+'.exportedNegative').join(' '):support?name+' '+resultNs(support)+'.exportedNegative':name
  const result=call(f,actual),z='g'+aux.length
  aux.push({result,z,at:call(lemma,[...actual,result]),atVar:call(lemma,[...bound,z])})
  return [result,z]
}

export function proposition(t,env=[]){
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
    odd:['oddNat','nOddIff'],prime:['primeNat','nPrimeIff'],primePow:['BoundedPrimePow','nPrimePowIff Peanlib.Checked.power_total.exportedNegative'],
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
  if(!minSupport.includes(id)&&!countSupport.includes(id)&&!ippOrdSupport.includes(id))paths(id)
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
  const [statement,logical]=proposition(target.ast)
  const limit=target.name==='Nat.exists_infinite_primes'
  const extra=limit?['factorial_total','least_prime_le_factorial_succ']:[]
  const proof=limit?'primeWindowIff '+extra.map(id=>resultNs(id)+'.exportedNegative').join(' '):logical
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
  const needs=[...new Set(target.requires.map(k=>graphFns[k]?.[2]).filter(Boolean).concat(extra))]
  return {id,needs,ast:target.ast,normalized:target.requires.some(p=>['prime','odd','totient','multichoose'].includes(p)),name:target.name,module:'Mathlib.'+target.path.replaceAll('/','.'),prelude,cert,code,statement,task:r.sha256.task,replay:r.sha256.replay}
}

// Every non-primitive recursion needs its own proved totality. Include
// each auxiliary replay once, outside the count of original signatures.
export function auxiliaryProofs(rows){
  const ids=new Set(rows.map(r=>r.id))
  const dependencies=[...new Set(rows.flatMap(r=>r.needs??[]))].sort()
  return dependencies.filter(id=>!ids.has(id)).map(id=>{
    if(minSupport.includes(id)||countSupport.includes(id)||ippOrdSupport.includes(id)){const d=((countSupport.includes(id)||ippOrdSupport.includes(id))?'.work/nat-roots13/gateway/':'.work/nat-minfac12/gateway/')+id,evidence=JSON.parse(read(d+'/evidence.json')),replay=read(d+'/Replay.lean');for(const [f,k] of [['task.json','task'],['proof.json','proof'],['Replay.lean','replay']])if(sha(read(d+'/'+f))!==evidence.sha256[k])throw Error(id+' receipt '+k);return {id,auxiliary:true,evidence,...replayParts(id,replay),task:evidence.sha256.task,replay:evidence.sha256.replay}}
    const evidence=receipt(id)
    return {id,auxiliary:true,evidence,...replayParts(id),
      task:evidence.sha256.task,replay:evidence.sha256.replay}
  })
}

function baseComparisonLemmas(){
  return read('survey/Graphs.lean').replace(/^import .+$/gm,'')
    .replace('end Peanlib.Compare',read('survey/Numbers.lean.inc')+'\n'+read('survey/Recurrence.lean.inc')+'\n'+
      read('survey/Roots.lean.inc')+'\n'+read('survey/Logarithms.lean.inc')+'\n'+
      read('survey/Fibonacci.lean.inc')+'\n'+read('survey/Choose.lean.inc')+'\n'+
      read('survey/Bounded.lean.inc')+'\n'+read('survey/Elementary.lean.inc')+'\n'+read('survey/Totient.lean.inc')+'\n'+
      read('survey/Selections.lean.inc')+'\nend Peanlib.Compare')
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

// A proof of the correspondence for a whole statement is assembled from
// the two-way conversion of one predicate and ordinary logical congruence.
// No proof of a Mathlib theorem occurs in an adapter.
function primeChange(t,env=[]){
  const [op,...args]=t
  if(op==='prime')return call('Peanlib.MathlibView.primeIff',[proofTerm(args[0],env)[0]])
  if(op==='all'||op==='ex'){
    const x='a'+env.length,body=primeChange(args[0],[x,...env])
    if(body==='Iff.rfl')return body
    return call(op==='all'?"forall_congr'":'exists_congr',
      ['(fun '+(body.includes(x)?x:'_')+' : Nat => '+body+')'])
  }
  if(op==='not'){
    const body=primeChange(args[0],env)
    return body==='Iff.rfl'?body:call('imp_congr',[body,'Iff.rfl'])
  }
  const logic={imp:'imp_congr',iff:'Peanlib.MathlibView.mapIff',and:'and_congr',or:'or_congr'}
  if(!Object.hasOwn(logic,op))return 'Iff.rfl'
  const subs=args.map(a=>primeChange(a,env))
  return subs.every(s=>s==='Iff.rfl')?'Iff.rfl':call(logic[op],subs)
}

const asMathlib=id=>'Peanlib.AsMathlib.'+id
export function adapter({statement,id,ast}){
  const same=statement.replaceAll(/\bprimeNat\b/g,'Peanlib.MathlibView.prime')
  const proof=resultNs(id)+'.original'
  if(same===statement)return {type:same,body:proof}
  return {type:same,body:'(show '+statement+' ↔ '+same+' from\n    '+primeChange(ast)+').mp '+proof}
}

export function mathlibModule(rows,base){
  const imports=[...new Set(rows.map(r=>r.module))].sort()
  const clean=rows.filter(r=>r.normalized)
  const view=clean.some(r=>r.statement.includes('primeNat'))?read('survey/PrimeView.lean.inc'):''
  const declarations=clean.map(row=>{
    const {type,body}=adapter(row)
    return 'theorem '+asMathlib(row.id)+' :\n    '+type+' :=\n  '+body
  })
  const pairs=rows.map(({name,id,normalized})=>'    ('+sourceName(name)+', ``'+resultNs(id)+'.original, `'+asMathlib(id)+', '+Boolean(normalized)+')')
  return `import ${base}
${imports.map(m=>'import '+m).join('\n')}

set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
${view}
open Peanlib.Compare
${declarations.join('\n\n')}

-- Check both the PA-derived clean theorem and its exact external view.
-- No theorem at a dependency-bearing spelling is saved. Kernel conversion
-- compares the types themselves. A typed let checks the actual application
-- at the unmodified Mathlib type, including its implicit arguments.
open Lean in
run_cmd do
  let pairs : List (Name × Name × Name × Bool) := [
${pairs.join(',\n')}]
  let mut count := 0
  for (source, proof, aliasName, normalized) in pairs do
    let env ← getEnv
    let some (.thmInfo t) := env.find? source | throwError "not a theorem: {source}"
    let some (.thmInfo p) := env.find? proof | throwError "missing Peanlib theorem: {proof}"
    unless t.levelParams.isEmpty && p.levelParams.isEmpty do throwError "unexpected universe parameters"
    unless normalized do
      Elab.Command.liftCoreM <| addDecl (.thmDecl { name := aliasName, levelParams := [], type := t.type, value := mkConst proof })
    let next ← getEnv
    let some (.thmInfo q) := next.find? aliasName | throwError "missing exact theorem: {aliasName}"
    unless q.levelParams.isEmpty do throwError "unexpected parameters: {aliasName}"
    let refs := q.value.getUsedConstants
    if refs.contains source then throwError "exact alias refers to original proof: {source}"
    unless refs.contains proof do throwError "missing PA-derived proof: {proof}"
    for n in [proof, aliasName] do
      let deps ← collectAxioms n
      unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"
    let .ok true := Kernel.isDefEq next {} t.type q.type
      | throwError "kernel rejected type conversion: {source}"
    let term := Expr.letE \`checked t.type (mkConst aliasName) (.bvar 0) false
    let .ok _ := Kernel.check next {} term
      | throwError "kernel rejected assignment: {source}"
    count := count + 1
  IO.println s!"Kernel checked {count} original Mathlib signatures with zero axioms."
`
}
// Re-import the compiled module. Reconstruct the exact source type and
// compare it to the stored theorem independently of the adapter code.
// Compare the audited type-level dependencies as well. A new dependency
// upstream can never be silently accepted as an "erasure".
export function importAudit(rows,dependencies,base='AsMathlib'){
  const pairs=rows.map(({name,id})=>'    ('+sourceName(name)+', ``'+asMathlib(id)+', #'+JSON.stringify(dependencies.get(name))+')')
  return `import ${base}

set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
open Lean in
run_cmd do
  let rows : Array (Name × Name × Array String) := #[
${pairs.join(',\n')}]
  let mut cache : NameMap (Array Name) := {}
  for (source, aliasName, expected) in rows do
    let env ← getEnv
    let some (.thmInfo t) := env.find? source | throwError "missing source: {source}"
    let some (.thmInfo p) := env.find? aliasName | throwError "missing export: {aliasName}"
    let deps ← collectAxioms aliasName
    unless deps.isEmpty do throwError "unexpected axioms in {aliasName} = {deps}"
    let .ok true := Kernel.isDefEq env {} t.type p.type
      | throwError "different type after import: {source}"
    let mut found : Array String := #[]
    for c in t.type.getUsedConstants do
      let ds ← match cache.find? c with
        | some a => pure a
        | none => collectAxioms c
      cache := cache.insert c ds
      for a in ds do
        unless found.contains a.toString do found := found.push a.toString
    unless found.size == expected.size && expected.all found.contains do
      throwError "unexpected original type dependencies in {source} = {found}"
  IO.println s!"Re-imported {rows.size} axiom-free theorems at the exact source types."
`
}

export function supportIds(ast) {
  const needs=new Set()
  function visit(t){if(!Array.isArray(t))return;const p=graphFns[t[0]]?.[2];if(Array.isArray(p))for(const i of p)needs.add(i);else if(p)needs.add(p);for(const x of t.slice(1))visit(x)}
  visit(ast);if(JSON.stringify(ast).includes('"primePow"')&&JSON.stringify(ast).includes('"div"')&&JSON.stringify(ast).includes('"ex"'))for(const i of ['scope_ipp_ordcompl_bound','nat_prime_two'])needs.add(i);if(JSON.stringify(ast).includes('"primePow"'))for(const i of ['power_total','nat_mul_le_pow','nat_prime_dvd_mul'])needs.add(i);return [...needs].sort()
}

function valuationComparisonLemmas(){return baseComparisonLemmas()+'\n'+['CleanView.lean','Spec.lean','ValueComparison.lean'].map(f=>read('.work/nat-valuation10/'+f).replace(/^import .+$/gm,'').replace(/^#print axioms .+$/gm,'')).join('\n')} 

export function comparisonLemmas(){return valuationComparisonLemmas()+'\n'+['.work/nat-valuation10/PrimeDecision.lean','.work/nat-factorization11/FactorComparison.lean','.work/nat-minfac12/MinFacSupport.lean.inc','.work/nat-minfac12/MinFacRelation.lean.inc','.work/nat-roots13/PrimeCountingSupport.lean.inc','.work/nat-roots13/PrimePowerSupport.lean.inc','.work/nat-roots13/IsPrimePowSupport.lean.inc'].map(p=>read(p).replace(/^import .+$/gm,'').replace(/^#print axioms .+$/gm,'')).join('\n')} 



