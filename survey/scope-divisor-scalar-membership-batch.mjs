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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','divisor-scalar-membership')
const host='import Mathlib.NumberTheory.Divisors\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDivisorsAntidiagonalList.lean.inc')+'\n'+read('survey/ScopeDivisorScalarGateway.lean.inc')+'\n'+read('survey/ScopeDivisorScalarMembership.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 [
  "mem",
  "mem_divisors",
  "∀ {d n : Nat}, (d∈Peanlib.ScopeListSum.divisorNatList n ↔ d∣n ∧ n≠0)",
  "",
  "\n  intro d n\n  constructor\n  · intro h\n    constructor\n    · let : Decidable (d∣n) := cleanDvdDec d n\n      apply Decidable.byContradiction\n      intro bad\n      apply Replay.exportedNegative\n      intro bound rest\n      apply rest\n      intro active rest\n      apply rest\n      intro quotLaw rest\n      apply rest\n      intro prodLaw rest\n      apply rest\n      intro subsetLaw rest\n      apply rest\n      intro oneLtLaw rest\n      apply rest\n      intro transD rest\n      apply rest\n      intro one rest\n      apply rest\n      intro self irrefl\n      exact bad ((divScalarForward active n d h).1)\n    · intro e\n      apply Replay.exportedNegative\n      intro bound rest\n      apply rest\n      intro active rest\n      apply rest\n      intro quotLaw rest\n      apply rest\n      intro prodLaw rest\n      apply rest\n      intro subsetLaw rest\n      apply rest\n      intro oneLtLaw rest\n      apply rest\n      intro transD rest\n      apply rest\n      intro one rest\n      apply rest\n      intro self irrefl\n      exact (divScalarForward active n d h).2 e\n  · intro h\n    let : Decidable (d∈divisorNatList n) := divListMemDecision d _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (divScalarBackward bound n d h.1 h.2)"
 ],
 [
  "proper_mem",
  "mem_properDivisors",
  "∀ {d n : Nat}, (d∈Peanlib.ScopeListSum.properDivisorNatList n ↔ d∣n ∧ d<n)",
  "",
  "\n  intro d n\n  constructor\n  · exact properScalarForward n d\n  · intro h\n    let : Decidable (d∈properDivisorNatList n) := divListMemDecision d _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (properScalarBackward bound n d h.1 h.2)"
 ],
 [
  "not_self_proper",
  "self_notMem_properDivisors",
  "∀ {n : Nat}, n∉Peanlib.ScopeListSum.properDivisorNatList n",
  "",
  "\n  intro n h\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact irrefl n ((nLtIff _ _).mpr (properScalarForward n n h).2)"
 ],
 [
  "dvd",
  "dvd_of_mem_divisors",
  "∀ {d n : Nat}, d∈Peanlib.ScopeListSum.divisorNatList n → d∣n",
  "",
  "\n  intro d n h\n  let : Decidable (d∣n) := cleanDvdDec d n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad (divisorDvdValue (transD d n n (divisorDvdGraph (divNatPosBound h).2.2) (self n)))"
 ],
 [
  "nezero",
  "ne_zero_of_mem_divisors",
  "∀ {d n : Nat}, d∈Peanlib.ScopeListSum.divisorNatList n → n≠0",
  "",
  "\n  intro d n h e\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact (divScalarForward active n d h).2 e"
 ],
 [
  "one_mem",
  "one_mem_divisors",
  "∀ {n : Nat}, (1∈Peanlib.ScopeListSum.divisorNatList n ↔ n≠0)",
  "",
  "\n  intro n\n  constructor\n  · intro h e\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact (divScalarForward active n 1 h).2 e\n  · intro hn\n    let : Decidable (1∈divisorNatList n) := divListMemDecision 1 _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (divScalarOneMem bound one n hn)"
 ],
 [
  "self",
  "mem_divisors_self",
  "∀ (n : Nat), n≠0 → n∈Peanlib.ScopeListSum.divisorNatList n",
  "",
  "\n  intro n hn\n  let : Decidable (n∈divisorNatList n) := divListMemDecision n _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad (divScalarSelfMem bound self n hn)"
 ],
 [
  "divisor_le",
  "divisor_le",
  "∀ {d n : Nat}, d∈Peanlib.ScopeListSum.divisorNatList n → d≤n",
  "",
  "\n  intro d n h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad ((divScalarBoundsValue bound n d (divScalarForward active n d h).2 (divScalarForward active n d h).1).2)"
 ],
 [
  "pos_mem",
  "pos_of_mem_divisors",
  "∀ {n d : Nat}, d∈Peanlib.ScopeListSum.divisorNatList n → 0<d",
  "",
  "\n  intro n d h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad ((divScalarBoundsValue bound n d (divScalarForward active n d h).2 (divScalarForward active n d h).1).1)"
 ],
 [
  "pos_proper",
  "pos_of_mem_properDivisors",
  "∀ {n d : Nat}, d∈Peanlib.ScopeListSum.properDivisorNatList n → 0<d",
  "",
  "\n  intro n d h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad ((divScalarBoundsValue bound n d (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le d) (properScalarForward n d h).2)) (properScalarForward n d h).1).1)"
 ],
 [
  "one_proper",
  "one_mem_properDivisors_iff_one_lt",
  "∀ {n : Nat}, (1∈Peanlib.ScopeListSum.properDivisorNatList n ↔ 1<n)",
  "",
  "\n  intro n\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (properScalarOneLt oneLtLaw n 1 h)\n  · intro hn\n    let : Decidable (1∈properDivisorNatList n) := divListMemDecision 1 _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (properScalarOneMem bound one n hn)"
 ],
 [
  "proper_gt",
  "one_lt_of_mem_properDivisors",
  "∀ {d n : Nat}, d∈Peanlib.ScopeListSum.properDivisorNatList n → 1<n",
  "",
  "\n  intro d n h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad (properScalarOneLt oneLtLaw n d h)"
 ],
 [
  "proper_quot_gt",
  "one_lt_div_of_mem_properDivisors",
  "∀ {d n : Nat}, d∈Peanlib.ScopeListSum.properDivisorNatList n → 1<n/d",
  "",
  "\n  intro d n h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad (properScalarOneLtQuot quotLaw n d h)"
 ],
 [
  "proper_exists",
  "mem_properDivisors_iff_exists",
  "∀ {d n : Nat}, n≠0 → (d∈Peanlib.ScopeListSum.properDivisorNatList n ↔ ∃ k : Nat, 1<k ∧ n=d*k)",
  "",
  "\n  intro d n hn\n  constructor\n  · intro h\n    refine ⟨n/d,?_,properScalarFactorEq n d h⟩\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (properScalarOneLtQuot quotLaw n d h)\n  · intro ⟨k,hk,e⟩\n    let : Decidable (d∈properDivisorNatList n) := divListMemDecision d _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (properScalarBackward bound n d ⟨k,e⟩ ((nLtIff _ _).mp (prodLaw n d k hn e.symm ((nLtIff _ _).mpr hk))))"
 ],
 [
  "nonempty",
  "nonempty_divisors",
  "∀ {n : Nat}, ((∃ d : Nat,d∈Peanlib.ScopeListSum.divisorNatList n) ↔ n≠0)",
  "",
  "\n  intro n\n  constructor\n  · intro ⟨d,h⟩ e\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact (divScalarForward active n d h).2 e\n  · intro hn\n    refine ⟨1,?_⟩\n    let : Decidable (1∈divisorNatList n) := divListMemDecision 1 _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (divScalarOneMem bound one n hn)"
 ],
 [
  "nonempty_proper",
  "nonempty_properDivisors",
  "∀ {n : Nat}, ((∃ d : Nat,d∈Peanlib.ScopeListSum.properDivisorNatList n) ↔ 1<n)",
  "",
  "\n  intro n\n  constructor\n  · intro ⟨d,h⟩\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (properScalarOneLt oneLtLaw n d h)\n  · intro hn\n    refine ⟨1,?_⟩\n    let : Decidable (1∈properDivisorNatList n) := divListMemDecision 1 _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro quotLaw rest\n    apply rest\n    intro prodLaw rest\n    apply rest\n    intro subsetLaw rest\n    apply rest\n    intro oneLtLaw rest\n    apply rest\n    intro transD rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self irrefl\n    exact bad (properScalarOneMem bound one n hn)"
 ],
 [
  "subset",
  "divisors_subset_of_dvd",
  "∀ {n m : Nat}, n≠0 → m∣n → ∀ {d : Nat},d∈Peanlib.ScopeListSum.divisorNatList m→d∈Peanlib.ScopeListSum.divisorNatList n",
  "",
  "\n  intro n m hn h d hd\n  let : Decidable (d∈divisorNatList n) := divListMemDecision d _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad (divScalarSubset bound active transD n m hn h hd)"
 ],
 [
  "proper_subset",
  "properDivisors_subset_divisors",
  "∀ {n : Nat} {d : Nat}, d∈Peanlib.ScopeListSum.properDivisorNatList n → d∈Peanlib.ScopeListSum.divisorNatList n",
  "",
  "\n  intro n d h\n  let : Decidable (d∈divisorNatList n) := divListMemDecision d _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad (divScalarBackward bound n d (properScalarForward n d h).1 (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le d) (properScalarForward n d h).2)))"
 ],
 [
  "subset_proper",
  "divisors_subset_properDivisors",
  "∀ {n m : Nat}, n≠0 → m∣n → m≠n → ∀ {d : Nat},d∈Peanlib.ScopeListSum.divisorNatList m→d∈Peanlib.ScopeListSum.properDivisorNatList n",
  "",
  "\n  intro n m hn h hne d hd\n  let : Decidable (d∈properDivisorNatList n) := divListMemDecision d _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro quotLaw rest\n  apply rest\n  intro prodLaw rest\n  apply rest\n  intro subsetLaw rest\n  apply rest\n  intro oneLtLaw rest\n  apply rest\n  intro transD rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self irrefl\n  exact bad (divScalarSubsetProper bound active subsetLaw n m hn h hne hd)"
 ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_divisor_scalar_membership',f)))copyFileSync(join(stage,'scope_divisor_scalar_membership',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_divisor_scalar_membership_'+key,dir=batchDir,sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-divisor-scalar-membership',arithmeticStatement:'PA divisor pair product bounds and exact quotient, strict index and opposing second-component order, swap and base arithmetic; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
