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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','primefactors-cardinality')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Factors\nimport Mathlib.NumberTheory.ArithmeticFunction.Misc\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeMinFacRoots.lean.inc')+'\n'+read('survey/ScopeMinFac.lean.inc')+'\n'+read('survey/ScopePrimeFactorsProduct.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopePrimeFactorsLeast.lean.inc')+'\n'+read('survey/ScopePrimeFactorsMember.lean.inc')+'\n'+read('survey/ScopePrimeFactorsPrimeDvd.lean.inc')+'\n'+read('survey/ScopePrimeFactorsUnique.lean.inc')+'\n'+read('survey/ScopePrimeFactorsRecursion.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopePrimeFactorsCardinality.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 [
  "apply",
  "cardFactors_apply",
  "∀ {n : Nat}, Peanlib.ScopeListSum.primeCard n=(Peanlib.ScopeListSum.cleanPrimeFactorsList n).length",
  "",
  "\n  intro n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q reflLaw\n  exact bad (reflLaw (primeCard n))"
 ],
 [
  "zero",
  "cardFactors_zero",
  "Peanlib.ScopeListSum.primeCard 0=0",
  "",
  "\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q reflLaw\n  exact bad (congrArg List.length (factorBaseFromPA 0 z))"
 ],
 [
  "one",
  "cardFactors_one",
  "Peanlib.ScopeListSum.primeCard 1=0",
  "",
  "\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q reflLaw\n  exact bad (congrArg List.length (factorBaseFromPA 1 o))"
 ],
 [
  "zero_iff",
  "cardFactors_eq_zero_iff_eq_zero_or_one",
  "∀ {n : Nat}, (Peanlib.ScopeListSum.primeCard n=0 ↔ n=0 ∨ n=1)",
  "",
  "\n  intro n\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q reflLaw\n    exact bad ((factorCardZeroIff z o q n).mp h)\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q reflLaw\n    exact bad ((factorCardZeroIff z o q n).mpr h)"
 ],
 [
  "pos_iff",
  "cardFactors_pos_iff_one_lt",
  "∀ {n : Nat}, (0<Peanlib.ScopeListSum.primeCard n ↔ 1<n)",
  "",
  "\n  intro n\n  constructor\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q reflLaw\n    exact bad ((factorCardPosIff z o q n).mp h)\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q reflLaw\n    exact bad ((factorCardPosIff z o q n).mpr h)"
 ],
 [
  "prime_iff",
  "cardFactors_eq_one_iff_prime",
  "∀ {n : Nat}, (Peanlib.ScopeListSum.primeCard n=1 ↔ Peanlib.ScopeListSum.factorPrime n)",
  "",
  "\n  intro n\n  constructor\n  · intro h\n    let : Decidable (factorPrime n) := Peanlib.FactorizationView.primeDecision n\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q reflLaw\n    exact bad (factorPrimeOfCardOne app product base evenLaw advance terminal leastPrime z n h)\n  · intro hp\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q reflLaw\n    exact bad (factorCardPrimeOne app product base evenLaw advance terminal leastPrime occurs cancel n hp)"
 ],
 [
  "mul",
  "cardFactors_mul",
  "∀ {m n : Nat}, m≠0 → n≠0 → Peanlib.ScopeListSum.primeCard (m*n)=Peanlib.ScopeListSum.primeCard m+Peanlib.ScopeListSum.primeCard n",
  "",
  "\n  intro m n hm hn\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q reflLaw\n  exact bad (factorCardMul app product base evenLaw advance terminal leastPrime occurs cancel m n hm hn)"
 ],
 [
  "prime",
  "cardFactors_apply_prime",
  "∀ {p : Nat}, Peanlib.ScopeListSum.factorPrime p → Peanlib.ScopeListSum.primeCard p=1",
  "",
  "\n  intro p hp\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q reflLaw\n  exact bad (factorCardPrimeOne app product base evenLaw advance terminal leastPrime occurs cancel p hp)"
 ],
 [
  "pow",
  "cardFactors_pow",
  "∀ {m k : Nat}, Peanlib.ScopeListSum.primeCard (Nat.pow m k)=k*Peanlib.ScopeListSum.primeCard m",
  "",
  "\n  intro m k\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q reflLaw\n  exact bad (factorCardPow app product base evenLaw advance terminal leastPrime occurs cancel z o m k)"
 ],
 [
  "prime_pow",
  "cardFactors_apply_prime_pow",
  "∀ {p k : Nat}, Peanlib.ScopeListSum.factorPrime p → Peanlib.ScopeListSum.primeCard (Nat.pow p k)=k",
  "",
  "\n  intro p k hp\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q reflLaw\n  exact bad ((congrArg List.length (factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p hp k)).trans (replicateLenClean k p))"
 ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_primefactors_cardinality_'+key,dir=join(stage,id),sourceName='ArithmeticFunction.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
 mkdirSync(dir,{recursive:true}); for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean'])if(existsSync(join(stage,'scope_primefactors_cardinality',f)))copyFileSync(join(stage,'scope_primefactors_cardinality',f),join(dir,f));
 const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+'theorem digits_exact_'+key+' : '+type+' := by'+body+'\nend Peanlib.ScopeListSum\n#print axioms '+proof+'\n'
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-clean-primefactors-cardinality',arithmeticStatement:'PA complete least-factor search, reverse factor product trace, product member divisor induction and Euclidean prime occurrence induction and multiplication cancellation; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
