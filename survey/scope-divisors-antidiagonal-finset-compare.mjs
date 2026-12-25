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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','divisors-antidiagonal-finset')
const host='import Mathlib.NumberTheory.Divisors\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDivisorsAntidiagonalList.lean.inc')+'\n'+read('survey/ScopeDivisorScalarGateway.lean.inc')+'\n'+read('survey/ScopeDivisorScalarMembership.lean.inc')+'\n'+read('survey/ScopeDivisorsAntidiagonalFinset.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 [
  "mem",
  "mem_divisorsAntidiagonal",
  "∀ {n : Nat} {p : Nat × Nat}, (p∈Peanlib.ScopeListSum.divisorPairList n ↔ p.1*p.2=n ∧ n≠0)",
  "",
  "\n  intro n p\n  constructor\n  · intro h\n    constructor\n    ·\n      apply Decidable.byContradiction\n      intro bad\n      apply Replay.exportedNegative\n      intro strict rest\n      apply rest\n      intro bounds rest\n      apply rest\n      intro active rest\n      apply rest\n      intro order rest\n      apply rest\n      intro swapLaw oneLaw\n      exact bad ((divisorPairMembershipForward active n p h).1)\n    · intro e\n      apply Replay.exportedNegative\n      intro strict rest\n      apply rest\n      intro bounds rest\n      apply rest\n      intro active rest\n      apply rest\n      intro order rest\n      apply rest\n      intro swapLaw oneLaw\n      exact (divisorPairMembershipForward active n p h).2 e\n  · intro h\n    let : Decidable (p∈divisorPairList n) := pairMemDecision p _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro strict rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro order rest\n    apply rest\n    intro swapLaw oneLaw\n    exact bad (divisorPairMembershipBack bounds n p h.1 h.2)"
 ],
 [
  "nonzero",
  "ne_zero_of_mem_divisorsAntidiagonal",
  "∀ {n : Nat} {p : Nat × Nat}, p∈Peanlib.ScopeListSum.divisorPairList n→p.1≠0 ∧ p.2≠0",
  "",
  "\n  intro n p h\n  constructor\n  · intro e\n    apply Replay.exportedNegative\n    intro strict rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro order rest\n    apply rest\n    intro swapLaw oneLaw\n    exact (divisorPairComponentsNonzero bounds active n p h).1 e\n  · intro e\n    apply Replay.exportedNegative\n    intro strict rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro order rest\n    apply rest\n    intro swapLaw oneLaw\n    exact (divisorPairComponentsNonzero bounds active n p h).2 e"
 ],
 [
  "left",
  "left_ne_zero_of_mem_divisorsAntidiagonal",
  "∀ {n : Nat} {p : Nat × Nat}, p∈Peanlib.ScopeListSum.divisorPairList n→p.1≠0",
  "",
  "\n  intro n p h e\n  apply Replay.exportedNegative\n  intro strict rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro active rest\n  apply rest\n  intro order rest\n  apply rest\n  intro swapLaw oneLaw\n  exact (divisorPairComponentsNonzero bounds active n p h).1 e"
 ],
 [
  "right",
  "right_ne_zero_of_mem_divisorsAntidiagonal",
  "∀ {n : Nat} {p : Nat × Nat}, p∈Peanlib.ScopeListSum.divisorPairList n→p.2≠0",
  "",
  "\n  intro n p h e\n  apply Replay.exportedNegative\n  intro strict rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro active rest\n  apply rest\n  intro order rest\n  apply rest\n  intro swapLaw oneLaw\n  exact (divisorPairComponentsNonzero bounds active n p h).2 e"
 ],
 [
  "swap",
  "swap_mem_divisorsAntidiagonal",
  "∀ {n : Nat} {p : Nat × Nat}, (p.swap∈Peanlib.ScopeListSum.divisorPairList n ↔ p∈Peanlib.ScopeListSum.divisorPairList n)",
  "",
  "\n  intro n p\n  constructor\n  · intro h\n    let : Decidable (p∈divisorPairList n) := pairMemDecision p _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro strict rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro order rest\n    apply rest\n    intro swapLaw oneLaw\n    exact bad ((divisorPairSwapMem bounds active swapLaw n p).mp h)\n  · intro h\n    let : Decidable (p.swap∈divisorPairList n) := pairMemDecision p.swap _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro strict rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro order rest\n    apply rest\n    intro swapLaw oneLaw\n    exact bad ((divisorPairSwapMem bounds active swapLaw n p).mpr h)"
 ],
 [
  "prod_mk",
  "prodMk_mem_divisorsAntidiag",
  "∀ {n x y : Nat}, n≠0→((x,y)∈Peanlib.ScopeListSum.divisorPairList n ↔ x*y=n)",
  "",
  "\n  intro n x y hn\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro strict rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro order rest\n    apply rest\n    intro swapLaw oneLaw\n    exact bad ((divisorPairMembershipForward active n (x,y) h).1)\n  · intro e\n    let : Decidable ((x,y)∈divisorPairList n) := pairMemDecision (x,y) _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro strict rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro order rest\n    apply rest\n    intro swapLaw oneLaw\n    exact bad (divisorPairMembershipBack bounds n (x,y) e hn)"
 ],
 [
  "fst_mem",
  "fst_mem_divisors_of_mem_antidiagonal",
  "∀ {n : Nat} {p : Nat × Nat}, p∈Peanlib.ScopeListSum.divisorPairList n→p.1∈Peanlib.ScopeListSum.divisorNatList n",
  "",
  "\n  intro n p h\n  let : Decidable (p.1∈divisorNatList n) := divListMemDecision p.1 _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro strict rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro active rest\n  apply rest\n  intro order rest\n  apply rest\n  intro swapLaw oneLaw\n  exact bad (divisorPairFstMemScalar bounds active n p h)"
 ],
 [
  "snd_mem",
  "snd_mem_divisors_of_mem_antidiagonal",
  "∀ {n : Nat} {p : Nat × Nat}, p∈Peanlib.ScopeListSum.divisorPairList n→p.2∈Peanlib.ScopeListSum.divisorNatList n",
  "",
  "\n  intro n p h\n  let : Decidable (p.2∈divisorNatList n) := divListMemDecision p.2 _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro strict rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro active rest\n  apply rest\n  intro order rest\n  apply rest\n  intro swapLaw oneLaw\n  exact bad (divisorPairSndMemScalar bounds active swapLaw n p h)"
 ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_divisors_antidiagonal_list',f)))copyFileSync(join(stage,'scope_divisors_antidiagonal_list',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_divisors_antidiagonal_finset_'+key,dir=batchDir,sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
 try{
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
  for sibling in #[${proofNames.map(n=>String.fromCharCode(96)+n).join(",")} ] do
    if sibling != proof && clean.value.getUsedConstants.contains sibling then throwError "comparison theorem depends on a sibling target"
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
 writeFileSync(join(dir,'CheckNormalizedExact.lean'),audit)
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-divisor-antidiagonal-finset',arithmeticStatement:'PA divisor pair product bounds and exact quotient, strict index and opposing second-component order, swap and base arithmetic; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
