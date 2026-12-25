// Exact Horner source comparisons with mandatory fresh raw-type closure audit.
// Every saved theorem uses the same computational Nat semiring fields under a
// zero-axiom instance, then checks a typed let at the original pinned type.
import {readFileSync,writeFileSync,copyFileSync,mkdirSync,existsSync} from 'node:fs'
import {join,resolve,relative,delimiter} from 'node:path'
import {sha,run,pretty,read,here} from '../tools/environment.mjs'
import {expectedLog} from '../tools/records.mjs'
import {loadCatalog} from './catalog.mjs'
import {checkout,environment} from './workspace.mjs'
import assert from 'node:assert/strict'
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','bitindices-member-bound')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.BitIndices\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeNatBitwise.lean.inc')+'\n'+read('survey/ScopeBitIndices.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeDigitsDerived.lean.inc')+'\n'+read('survey/ScopeBitIndicesReconstruct.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopeDigitsZero.lean.inc')+'\n'+read('survey/ScopeBitIndicesMemberBound.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 ["member_pow","two_pow_le_of_mem_bitIndices",`∀ {a n : Nat}, a∈Peanlib.ScopeListSum.cleanBitIndices n → Nat.pow 2 a≤n`, ``, `
  intro a n h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro trace rest
  apply rest
  intro unary rest
  apply rest
  intro zeroLaw rest
  apply rest
  intro scale member
  exact bad (memberBitPowerValue app trace unary zeroLaw scale member a n h)`],
 ["not_self","notMem_bitIndices_self",`∀ (n : Nat), n∉Peanlib.ScopeListSum.cleanBitIndices n`, ``, `
  intro n h
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro trace rest
  apply rest
  intro unary rest
  apply rest
  intro zeroLaw rest
  apply rest
  intro scale rest
  apply rest
  intro member strict
  have p := memberBitPowerValue app trace unary zeroLaw scale member n n h
  exact Nat.not_lt_of_ge p ((nLtIff _ _).mp (strict n (Nat.pow 2 n) (bitPowerGraph app n)))`]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_bitindices_'+key,dir=join(stage,id),sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.bitindices_exact_'+key
 if(key==='false'||key==='true'){mkdirSync(dir,{recursive:true});for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,key==='false'?'scope_bitindices_even':'scope_bitindices_odd',f)))copyFileSync(join(stage,key==='false'?'scope_bitindices_even':'scope_bitindices_odd',f),join(dir,f))}
 const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+'theorem bitindices_exact_'+key+' : '+type+' := by'+body+'\nend Peanlib.ScopeListSum\n#print axioms '+proof+'\n'
 const audit=`import FiniteExact
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let source := \`${sourceName}
  let proof := \`${proof}
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  if clean.value.getUsedConstants.contains source then throwError "original theorem used as proof"
  unless clean.value.getUsedConstants.contains \`Replay.exportedNegative do throwError "unconditional PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
  let assignment := Expr.letE \`checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms ${proof}
`
 writeFileSync(join(dir,'FiniteExact.lean'),comparison);writeFileSync(join(dir,'CheckNormalizedExact.lean'),audit)
 const env={...mathlib,LEAN_PATH:dir+delimiter+mathlib.LEAN_PATH}
 const lean=(args,env)=>run('lean',args,{cwd:dir,env})
 if(!existsSync(join(dir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
 const cmp=lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env)
 assert.equal(cmp,expectedLog([proof]))
 const report=lean(['CheckNormalizedExact.lean'],env),rawDeps=JSON.parse(report.split('\n')[0]);assert.equal(report,JSON.stringify(rawDeps)+'\n'+expectedLog([proof]))
 const normalized=rawDeps.length>0
 const fresh=normalized?audit:`import FiniteExact\nexample : ${literal} := ${proof}\n#print axioms ${proof}\n`
 writeFileSync(join(dir,'CheckFiniteExact.lean'),fresh)
 const exact=lean(['CheckFiniteExact.lean'],env);assert.equal(exact,normalized?report:expectedLog([proof]))
 const dest=join(out,id);mkdirSync(dest,{recursive:true})
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json','FiniteExact.lean','CheckFiniteExact.lean'])copyFileSync(join(dir,f),join(dest,f))
 for(const f of ['Arithmetic.lean','arithmetic.json'])if(existsSync(join(dir,f)))copyFileSync(join(dir,f),join(dest,f))
 const rec=JSON.parse(readFileSync(join(dir,'evidence.json'),'utf8')),rel=f=>relative(root,join(dest,f)).replaceAll('\\','/')
 const matches=[...catalogue.files.values()].flatMap(x=>x.decls.filter(z=>z[0]===sourceName&&z[2]==='t'));assert.equal(matches.length,1,sourceName)
 const exactImport={theorem:proof,comparison_path:rel('FiniteExact.lean'),comparison_sha256:sha(comparison),fresh_import_path:rel('CheckFiniteExact.lean'),fresh_import_sha256:sha(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[]}
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-clean-bitindices-member-power',arithmeticStatement:'PA full binary reconstruction, finite member-Horner bound, and strict binary-power growth through exact normalized bit-index representation; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps;exactImport.source_type_axioms=rawDeps
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
