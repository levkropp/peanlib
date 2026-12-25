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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','divisor-sigma')
const host='import Mathlib.NumberTheory.ArithmeticFunction.Misc\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDivisorsAntidiagonalList.lean.inc')+'\n'+read('survey/ScopeDivisorScalarGateway.lean.inc')+'\n'+read('survey/ScopeDivisorScalarMembership.lean.inc')+'\n'+read('survey/ScopeDivisorSigma.lean.inc')+'\n'+read('survey/ScopeDivisorSigmaAppend.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 [
  "apply",
  "sigma_apply",
  "∀ {k n : Nat}, Peanlib.ScopeListSum.divisorSigma k n=Peanlib.ScopeListSum.divisorSigma k n",
  "",
  "\n  intro k n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad (reflLaw (divisorSigma k n))"
 ],
 [
  "zero_iff",
  "sigma_eq_zero",
  "∀ {k n : Nat}, (Peanlib.ScopeListSum.divisorSigma k n=0 ↔ n=0)",
  "",
  "\n  intro k n\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro hn\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro foldUpper rest\n    apply rest\n    intro foldMono rest\n    apply rest\n    intro sumLower rest\n    apply rest\n    intro powerPos rest\n    apply rest\n    intro powerMono rest\n    apply rest\n    intro powerBase rest\n    apply rest\n    intro powerOne rest\n    apply rest\n    intro powerZero powerExpOne\n    exact Nat.ne_of_gt (divisorSigmaPos app sumLower powerOne bound one k n hn) h\n  · intro h\n    subst n\n    rfl"
 ],
 [
  "pos_iff",
  "sigma_pos_iff",
  "∀ {k n : Nat}, (0<Peanlib.ScopeListSum.divisorSigma k n ↔ 0<n)",
  "",
  "\n  intro k n\n  constructor\n  · intro h\n    cases n with\n    | zero => exact False.elim (Nat.not_lt_zero _ h)\n    | succ n => exact Nat.zero_lt_succ _\n  · intro hn\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro foldUpper rest\n    apply rest\n    intro foldMono rest\n    apply rest\n    intro sumLower rest\n    apply rest\n    intro powerPos rest\n    apply rest\n    intro powerMono rest\n    apply rest\n    intro powerBase rest\n    apply rest\n    intro powerOne rest\n    apply rest\n    intro powerZero powerExpOne\n    exact bad (divisorSigmaPos app sumLower powerOne bound one k n (Nat.ne_of_gt hn))"
 ],
 [
  "pos",
  "sigma_pos",
  "∀ (k n : Nat), n≠0→0<Peanlib.ScopeListSum.divisorSigma k n",
  "",
  "\n  intro k n hn\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad (divisorSigmaPos app sumLower powerOne bound one k n hn)"
 ],
 [
  "zero_apply",
  "sigma_zero_apply",
  "∀ n : Nat, Peanlib.ScopeListSum.divisorSigma 0 n=(Peanlib.ScopeListSum.divisorNatList n).length",
  "",
  "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad (sigmaMapZeroSum app powerZero (divisorNatList n))"
 ],
 [
  "one_apply",
  "sigma_one_apply",
  "∀ n : Nat, Peanlib.ScopeListSum.divisorSigma 1 n=Peanlib.ScopeListSum.divisorPlainSum n",
  "",
  "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad ((sigmaMapOneSum powerExpOne (divisorNatList n)).trans (sigmaMapIdSum (divisorNatList n)).symm)"
 ],
 [
  "one",
  "sigma_one",
  "∀ k : Nat, Peanlib.ScopeListSum.divisorSigma k 1=1",
  "",
  "\n  intro k\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad (divisorSigmaOne one powerOne k)"
 ],
 [
  "mono",
  "sigma_mono",
  "∀ (k k' n : Nat), k≤k'→Peanlib.ScopeListSum.divisorSigma k n≤Peanlib.ScopeListSum.divisorSigma k' n",
  "",
  "\n  intro k k' n hk\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad (divisorSigmaMono app foldMono powerMono k k' n hk)"
 ],
 [
  "upper",
  "sigma_le_pow_succ",
  "∀ k n : Nat, Peanlib.ScopeListSum.divisorSigma k n≤Nat.pow n (k+1)",
  "",
  "\n  intro k n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad (divisorSigmaUpper app foldUpper powerBase k n)"
 ],
 [
  "one_iff",
  "sigma_eq_one_iff",
  "∀ (k n : Nat), (Peanlib.ScopeListSum.divisorSigma k n=1 ↔ n=1)",
  "",
  "\n  intro k n\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro hn\n    have hn2 : 1<n := by\n      cases n with\n      | zero => exact False.elim (Nat.noConfusion h)\n      | succ n =>\n        cases n with\n        | zero => exact False.elim (hn rfl)\n        | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro foldUpper rest\n    apply rest\n    intro foldMono rest\n    apply rest\n    intro sumLower rest\n    apply rest\n    intro powerPos rest\n    apply rest\n    intro powerMono rest\n    apply rest\n    intro powerBase rest\n    apply rest\n    intro powerOne rest\n    apply rest\n    intro powerZero powerExpOne\n    exact Nat.not_le_of_gt (show 1<2 from Nat.lt_succ_self _) (Eq.mp (congrArg (Nat.le 2) h) (divisorSigmaTwoLower app foldMono powerMono powerZero bound one self k n hn2))\n  · intro e\n    subst n\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro foldUpper rest\n    apply rest\n    intro foldMono rest\n    apply rest\n    intro sumLower rest\n    apply rest\n    intro powerPos rest\n    apply rest\n    intro powerMono rest\n    apply rest\n    intro powerBase rest\n    apply rest\n    intro powerOne rest\n    apply rest\n    intro powerZero powerExpOne\n    exact bad (divisorSigmaOne one powerOne k)"
 ],
 [
  "card_bound",
  "Nat.card_divisors_le_self",
  "∀ n : Nat, (Peanlib.ScopeListSum.divisorNatList n).length≤n",
  "",
  "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad (divisorCardBound app foldUpper n)"
 ],
 [
  "sum_proper",
  "Nat.sum_divisors_eq_sum_properDivisors_add_self",
  "∀ {n : Nat}, Peanlib.ScopeListSum.divisorPlainSum n=Peanlib.ScopeListSum.properPlainSum n+n",
  "",
  "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bound rest\n  apply rest\n  intro active rest\n  apply rest\n  intro one rest\n  apply rest\n  intro self rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro foldUpper rest\n  apply rest\n  intro foldMono rest\n  apply rest\n  intro sumLower rest\n  apply rest\n  intro powerPos rest\n  apply rest\n  intro powerMono rest\n  apply rest\n  intro powerBase rest\n  apply rest\n  intro powerOne rest\n  apply rest\n  intro powerZero powerExpOne\n  exact bad (divisorPlainSumProperAdd self n)"
 ],
 [
  "perfect_proper",
  "Nat.perfect_iff_sum_properDivisors",
  "∀ {n : Nat}, 0<n→(Peanlib.ScopeListSum.cleanPerfect n ↔ Peanlib.ScopeListSum.properPlainSum n=n)",
  "",
  "\n  intro n hn\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro foldUpper rest\n    apply rest\n    intro foldMono rest\n    apply rest\n    intro sumLower rest\n    apply rest\n    intro powerPos rest\n    apply rest\n    intro powerMono rest\n    apply rest\n    intro powerBase rest\n    apply rest\n    intro powerOne rest\n    apply rest\n    intro powerZero powerExpOne\n    exact bad (h.1.trans (reflLaw n))\n  · intro h; exact ⟨h,hn⟩"
 ],
 [
  "perfect_div",
  "Nat.perfect_iff_sum_divisors_eq_two_mul",
  "∀ {n : Nat}, 0<n→(Peanlib.ScopeListSum.cleanPerfect n ↔ Peanlib.ScopeListSum.divisorPlainSum n=2*n)",
  "",
  "\n  intro n hn\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro foldUpper rest\n    apply rest\n    intro foldMono rest\n    apply rest\n    intro sumLower rest\n    apply rest\n    intro powerPos rest\n    apply rest\n    intro powerMono rest\n    apply rest\n    intro powerBase rest\n    apply rest\n    intro powerOne rest\n    apply rest\n    intro powerZero powerExpOne\n    exact bad ((divisorPlainSumProperAdd self n).trans ((congrArg (·+n) h.1).trans (twoMulValue n).symm))\n  · intro h\n    refine ⟨?_,hn⟩\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bound rest\n    apply rest\n    intro active rest\n    apply rest\n    intro one rest\n    apply rest\n    intro self rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro foldUpper rest\n    apply rest\n    intro foldMono rest\n    apply rest\n    intro sumLower rest\n    apply rest\n    intro powerPos rest\n    apply rest\n    intro powerMono rest\n    apply rest\n    intro powerBase rest\n    apply rest\n    intro powerOne rest\n    apply rest\n    intro powerZero powerExpOne\n    exact bad ((undo n (properPlainSum n)).symm.trans ((congrArg (·-n) ((Nat.add_comm n (properPlainSum n)).trans ((divisorPlainSumProperAdd self n).symm.trans (h.trans (twoMulValue n))))).trans (undo n n)))"
 ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_divisor_sigma_trace',f)))copyFileSync(join(stage,'scope_divisor_sigma_trace',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_divisor_sigma_'+key,dir=batchDir,sourceName=source.startsWith('Nat.')?source:'ArithmeticFunction.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-divisor-sigma',arithmeticStatement:'PA arbitrary beta-coded additive fold bounds, simultaneous fold monotonicity, member lower bounds, natural divisor bounds, and power graph positivity/monotonicity/base laws; realized by concrete finite divisor sums. See the immutable task and standalone negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
