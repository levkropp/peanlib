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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','primefactors-scalar-ext')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Factors\nimport Mathlib.Data.Nat.Squarefree\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeMinFacRoots.lean.inc')+'\n'+read('survey/ScopeMinFac.lean.inc')+'\n'+read('survey/ScopePrimeFactorsProduct.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopePrimeFactorsLeast.lean.inc')+'\n'+read('survey/ScopePrimeFactorsMember.lean.inc')+'\n'+read('survey/ScopePrimeFactorsPrimeDvd.lean.inc')+'\n'+read('survey/ScopePrimeFactorsUnique.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSorted.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSublist.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSubperm.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSquarefree.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopePrimeFactorsCount.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSquarefreeCount.lean.inc')+'\n'+read('survey/ScopePrimeFactorsScalarExt.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 [
  "ext",
  "eq_of_factorization_eq",
  "∀ {a b : Nat}, a≠0 → b≠0 → (∀ p : Nat, Peanlib.FactorizationView.scalarFactor a p=Peanlib.FactorizationView.scalarFactor b p) → a=b",
  "",
  "\n  intro a b ha hb h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro total rest\n  apply rest\n  intro unique rest\n  apply rest\n  intro next sorted\n  exact bad (factorScalarExt app product base evenLaw advance terminal leastPrime occurs total unique a b ha hb h)"
 ],
 [
  "val_ext",
  "eq_iff_prime_padicValNat_eq",
  "∀ (a b : Nat), a≠0 → b≠0 → (a=b ↔ ∀ p : Nat, Peanlib.ScopeListSum.factorPrime p → Peanlib.ValuationView.padicValNat p a=Peanlib.ValuationView.padicValNat p b)",
  "",
  "\n  intro a b ha hb\n  constructor\n  · intro e p hp\n    cases e; rfl\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro total rest\n    apply rest\n    intro unique rest\n    apply rest\n    intro next sorted\n    exact bad (factorValExt app product base evenLaw advance terminal leastPrime occurs total unique a b ha hb h)"
 ],
 [
  "val_subperm",
  "le_padicValNat_iff_replicate_subperm_primeFactorsList",
  "∀ {a b n : Nat}, Peanlib.ScopeListSum.factorPrime a → b≠0 → (n≤Peanlib.ValuationView.padicValNat a b ↔ List.Subperm (List.replicate n a) (Peanlib.ScopeListSum.cleanPrimeFactorsList b))",
  "",
  "\n  intro a b n hp hb\n  constructor\n  · intro h\n    have sub : List.Sublist (List.replicate n a) (cleanPrimeFactorsList b) := by\n      let : Decidable (List.Sublist (List.replicate n a) (cleanPrimeFactorsList b)) := cleanSublistDec _ _\n      apply Decidable.byContradiction\n      intro bad\n      apply Replay.exportedNegative\n      intro app rest\n      apply rest\n      intro product rest\n      apply rest\n      intro member rest\n      apply rest\n      intro base rest\n      apply rest\n      intro evenLaw rest\n      apply rest\n      intro advance rest\n      apply rest\n      intro terminal rest\n      apply rest\n      intro leastPrime rest\n      apply rest\n      intro occurs rest\n      apply rest\n      intro cancel rest\n      apply rest\n      intro total rest\n      apply rest\n      intro unique rest\n      apply rest\n      intro next sorted\n      have eq := factorValCountEq app product base evenLaw advance terminal leastPrime occurs total unique b a hp\n      have low := Eq.mpr (congrArg (Nat.le n) eq) h\n      exact bad (replicateCountSublist a (cleanPrimeFactorsList b) n low)\n    exact ⟨_,List.Perm.refl _,sub⟩\n  · intro h\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro total rest\n    apply rest\n    intro unique rest\n    apply rest\n    intro next sorted\n    have low := Eq.mp (congrArg (fun t=>t≤permCount a (cleanPrimeFactorsList b)) (replicateCountSelf a n)) (subpermCountLeValue h a)\n    exact bad (Eq.mp (congrArg (Nat.le n) (factorValCountEq app product base evenLaw advance terminal leastPrime occurs total unique b a hp)) low)"
 ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_primefactors_scalar_ext_'+key,dir=join(stage,id),sourceName=(source.startsWith('Squarefree.')||source.startsWith('Nat.')||source.startsWith('le_padicValNat_'))?source:'Nat.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
 mkdirSync(dir,{recursive:true}); for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean'])if(existsSync(join(stage,'scope_primefactors_squarefree_count',f)))copyFileSync(join(stage,'scope_primefactors_squarefree_count',f),join(dir,f));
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-clean-primefactors-scalar-ext',arithmeticStatement:'PA complete least-factor search, reverse factor product trace, product member divisor induction and Euclidean prime occurrence induction and multiplication cancellation; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
