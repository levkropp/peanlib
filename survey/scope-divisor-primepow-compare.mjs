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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','divisor-primepow')
const host='import Mathlib.NumberTheory.ArithmeticFunction.Misc\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDivisorsAntidiagonalList.lean.inc')+'\n'+read('survey/ScopeDivisorScalarGateway.lean.inc')+'\n'+read('survey/ScopeDivisorScalarMembership.lean.inc')+'\n'+read('survey/ScopeDivisorSigma.lean.inc')+'\n'+read('survey/ScopeDivisorSigmaAppend.lean.inc')+'\n'+read('survey/ScopeDivisorsAntidiagonalReverse.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopeDivisorPrimePow.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 [
  "mem",
  "Nat.mem_divisors_prime_pow",
  "∀ {p : Nat}, Peanlib.ScopeListSum.CleanNatPrime p→∀ k : Nat,∀ {x : Nat}, (x∈Peanlib.ScopeListSum.divisorNatList (Nat.pow p k) ↔ ∃ j : Nat,j≤k ∧ x=Nat.pow p j)",
  "",
  "\n  intro p hp k x\n  constructor\n  · intro h\n    have hdiv := (divNatPosBound h).2.2\n    have hw : ∃ j : Nat,j<k+1 ∧ x=Nat.pow p j := by\n      let : Decidable (∃ j : Nat,j<k+1 ∧ x=Nat.pow p j) := boundedDivisorEx (fun j=>x=Nat.pow p j) (fun j=>Nat.decEq _ _) (k+1)\n      apply Decidable.byContradiction\n      intro bad\n      apply Replay.exportedNegative\n      intro app rest\n      apply rest\n      intro bounds rest\n      apply rest\n      intro active rest\n      apply rest\n      intro indexOrder rest\n      apply rest\n      intro powerLaw rest\n      apply rest\n      intro posLaw rest\n      apply rest\n      intro dvdLaw rest\n      apply rest\n      intro strictLaw rest\n      apply rest\n      intro mulLaw rest\n      apply rest\n      intro zeroLaw oneLaw\n      obtain ⟨j,hj,e⟩ := divisorPrimePowExponent app powerLaw p k x hp hdiv\n      exact bad ⟨j,Nat.lt_succ_of_le hj,e⟩\n    obtain ⟨j,hj,e⟩ := hw\n    exact ⟨j,Nat.le_of_lt_succ hj,e⟩\n  · intro h\n    let : Decidable (x∈divisorNatList (Nat.pow p k)) := divListMemDecision x _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro indexOrder rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro posLaw rest\n    apply rest\n    intro dvdLaw rest\n    apply rest\n    intro strictLaw rest\n    apply rest\n    intro mulLaw rest\n    apply rest\n    intro zeroLaw oneLaw\n    exact bad ((divisorPrimePowMem app bounds powerLaw posLaw dvdLaw p k x hp).mpr h)"
 ],
 [
  "proper_mem",
  "Nat.mem_properDivisors_prime_pow",
  "∀ {p : Nat}, Peanlib.ScopeListSum.CleanNatPrime p→∀ k : Nat,∀ {x : Nat}, (x∈Peanlib.ScopeListSum.properDivisorNatList (Nat.pow p k) ↔ ∃ j : Nat,∃ (_ : j<k), x=Nat.pow p j)",
  "",
  "\n  intro p hp k x\n  constructor\n  · intro h\n    have hw : ∃ j : Nat,j<k ∧ x=Nat.pow p j := by\n      let : Decidable (∃ j : Nat,j<k ∧ x=Nat.pow p j) := boundedDivisorEx (fun j=>x=Nat.pow p j) (fun j=>Nat.decEq _ _) k\n      apply Decidable.byContradiction\n      intro bad\n      apply Replay.exportedNegative\n      intro app rest\n      apply rest\n      intro bounds rest\n      apply rest\n      intro active rest\n      apply rest\n      intro indexOrder rest\n      apply rest\n      intro powerLaw rest\n      apply rest\n      intro posLaw rest\n      apply rest\n      intro dvdLaw rest\n      apply rest\n      intro strictLaw rest\n      apply rest\n      intro mulLaw rest\n      apply rest\n      intro zeroLaw oneLaw\n      exact bad ((properPrimePowMem app bounds powerLaw dvdLaw strictLaw p k x hp).mp h)\n    obtain ⟨j,hj,e⟩ := hw\n    exact ⟨j,hj,e⟩\n  · intro h\n    let : Decidable (x∈properDivisorNatList (Nat.pow p k)) := divListMemDecision x _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro bounds rest\n    apply rest\n    intro active rest\n    apply rest\n    intro indexOrder rest\n    apply rest\n    intro powerLaw rest\n    apply rest\n    intro posLaw rest\n    apply rest\n    intro dvdLaw rest\n    apply rest\n    intro strictLaw rest\n    apply rest\n    intro mulLaw rest\n    apply rest\n    intro zeroLaw oneLaw\n    obtain ⟨j,hj,e⟩ := h\n    exact bad ((properPrimePowMem app bounds powerLaw dvdLaw strictLaw p k x hp).mpr ⟨j,hj,e⟩)"
 ],
 [
  "sigma",
  "sigma_apply_prime_pow",
  "∀ {k p i : Nat}, Peanlib.ScopeListSum.CleanNatPrime p→Peanlib.ScopeListSum.divisorSigma k (Nat.pow p i)=Peanlib.ScopeListSum.sumNat ((List.range (i+1)).map (fun j=>Nat.pow p (j*k)))",
  "",
  "\n  intro k p i hp\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro active rest\n  apply rest\n  intro indexOrder rest\n  apply rest\n  intro powerLaw rest\n  apply rest\n  intro posLaw rest\n  apply rest\n  intro dvdLaw rest\n  apply rest\n  intro strictLaw rest\n  apply rest\n  intro mulLaw rest\n  apply rest\n  intro zeroLaw oneLaw\n  exact bad (divisorSigmaPrimePow app bounds indexOrder powerLaw posLaw dvdLaw strictLaw mulLaw k p i hp)"
 ],
 [
  "sigma_one",
  "sigma_one_apply_prime_pow",
  "∀ {p i : Nat}, Peanlib.ScopeListSum.CleanNatPrime p→Peanlib.ScopeListSum.divisorSigma 1 (Nat.pow p i)=Peanlib.ScopeListSum.sumNat ((List.range (i+1)).map (Nat.pow p))",
  "",
  "\n  intro p i hp\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro active rest\n  apply rest\n  intro indexOrder rest\n  apply rest\n  intro powerLaw rest\n  apply rest\n  intro posLaw rest\n  apply rest\n  intro dvdLaw rest\n  apply rest\n  intro strictLaw rest\n  apply rest\n  intro mulLaw rest\n  apply rest\n  intro zeroLaw oneLaw\n  exact bad ((sigmaMapOneSum oneLaw (divisorNatList (Nat.pow p i))).trans (congrArg sumNat (divisorPrimePowListEq app bounds indexOrder powerLaw posLaw dvdLaw strictLaw p i hp)))"
 ],
 [
  "sigma_zero",
  "sigma_zero_apply_prime_pow",
  "∀ {p i : Nat}, Peanlib.ScopeListSum.CleanNatPrime p→Peanlib.ScopeListSum.divisorSigma 0 (Nat.pow p i)=i+1",
  "",
  "\n  intro p i hp\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro bounds rest\n  apply rest\n  intro active rest\n  apply rest\n  intro indexOrder rest\n  apply rest\n  intro powerLaw rest\n  apply rest\n  intro posLaw rest\n  apply rest\n  intro dvdLaw rest\n  apply rest\n  intro strictLaw rest\n  apply rest\n  intro mulLaw rest\n  apply rest\n  intro zeroLaw oneLaw\n  exact bad ((sigmaMapZeroSum app zeroLaw (divisorNatList (Nat.pow p i))).trans ((congrArg List.length (divisorPrimePowListEq app bounds indexOrder powerLaw posLaw dvdLaw strictLaw p i hp)).trans ((sigmaMapLength (Nat.pow p) (List.range (i+1))).trans ((congrArg List.length (cleanRangeRange' (i+1))).trans (sigmaRangeLength 0 (i+1))))))"
 ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_divisor_primepow',f)))copyFileSync(join(stage,'scope_divisor_primepow',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_divisor_primepow_'+key,dir=batchDir,sourceName=source.startsWith('Nat.')?source:'ArithmeticFunction.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-divisor-primepow',arithmeticStatement:'PA complete induction on prime-power divisors and their bounded exponents, natural divisor bounds, power divisibility, strict exponent order, and exponent multiplication; realized by a finite mapped power list and exact scalar membership/fold. See the immutable task and standalone negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
