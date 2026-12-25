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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','primefactors-prime-dvd')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Factors\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeMinFacRoots.lean.inc')+'\n'+read('survey/ScopeMinFac.lean.inc')+'\n'+read('survey/ScopePrimeFactorsProduct.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopePrimeFactorsLeast.lean.inc')+'\n'+read('survey/ScopePrimeFactorsMember.lean.inc')+'\n'+read('survey/ScopePrimeFactorsPrimeDvd.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 ["iff_dvd","mem_primeFactorsList_iff_dvd",`∀ {n p : Nat}, n≠0 → Peanlib.ScopeListSum.factorPrime p → (p∈Peanlib.ScopeListSum.cleanPrimeFactorsList n ↔ p∣n)`, ``, `
  intro n p hn hp
  constructor
  · intro hm
    let : Decidable (p∣n) := cleanDvdDec p n
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime occurs
    exact bad (factorMemberDvdValue app product member hm)
  · intro hdvd
    let : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec p (cleanPrimeFactorsList n)
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime occurs
    exact bad (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hn hp hdvd)`],
 ["mem","mem_primeFactorsList",`∀ {n p : Nat}, n≠0 → (p∈Peanlib.ScopeListSum.cleanPrimeFactorsList n ↔ Peanlib.ScopeListSum.factorPrime p ∧ p∣n)`, ``, `
  intro n p hn
  constructor
  · intro hm
    constructor
    ·
      constructor
      · intro u
        apply Replay.exportedNegative
        intro app rest
        apply rest
        intro product rest
        apply rest
        intro member rest
        apply rest
        intro base rest
        apply rest
        intro evenLaw rest
        apply rest
        intro advance rest
        apply rest
        intro terminal rest
        apply rest
        intro leastPrime occurs
        exact (factorPrimeAtMember base evenLaw advance terminal leastPrime hm).not_isUnit u
      · intro a b e
        by_cases ha : a=1
        · exact Or.inl ((factorUnitOne a).mpr ha)
        · apply Or.inr
          apply (factorUnitOne b).mpr
          apply Decidable.byContradiction
          intro nb
          apply Replay.exportedNegative
          intro app rest
          apply rest
          intro product rest
          apply rest
          intro member rest
          apply rest
          intro base rest
          apply rest
          intro evenLaw rest
          apply rest
          intro advance rest
          apply rest
          intro terminal rest
          apply rest
          intro leastPrime occurs
          cases (factorPrimeAtMember base evenLaw advance terminal leastPrime hm).isUnit_or_isUnit e with
          | inl u => exact ha ((factorUnitOne a).mp u)
          | inr u => exact nb ((factorUnitOne b).mp u)
    ·
      let : Decidable (p∣n) := cleanDvdDec p n
      apply Decidable.byContradiction
      intro bad
      apply Replay.exportedNegative
      intro app rest
      apply rest
      intro product rest
      apply rest
      intro member rest
      apply rest
      intro base rest
      apply rest
      intro evenLaw rest
      apply rest
      intro advance rest
      apply rest
      intro terminal rest
      apply rest
      intro leastPrime occurs
      exact bad (factorMemberDvdValue app product member hm)
  · intro h
    let : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec p (cleanPrimeFactorsList n)
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime occurs
    exact bad (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hn h.1 h.2)`],
 ["mem_prime","mem_primeFactorsList'",`∀ {n p : Nat}, p∈Peanlib.ScopeListSum.cleanPrimeFactorsList n ↔ Peanlib.ScopeListSum.factorPrime p ∧ p∣n ∧ n≠0`, ``, `
  intro n p
  constructor
  · intro hm
    constructor
    ·
      constructor
      · intro u
        apply Replay.exportedNegative
        intro app rest
        apply rest
        intro product rest
        apply rest
        intro member rest
        apply rest
        intro base rest
        apply rest
        intro evenLaw rest
        apply rest
        intro advance rest
        apply rest
        intro terminal rest
        apply rest
        intro leastPrime occurs
        exact (factorPrimeAtMember base evenLaw advance terminal leastPrime hm).not_isUnit u
      · intro a b e
        by_cases ha : a=1
        · exact Or.inl ((factorUnitOne a).mpr ha)
        · apply Or.inr
          apply (factorUnitOne b).mpr
          apply Decidable.byContradiction
          intro nb
          apply Replay.exportedNegative
          intro app rest
          apply rest
          intro product rest
          apply rest
          intro member rest
          apply rest
          intro base rest
          apply rest
          intro evenLaw rest
          apply rest
          intro advance rest
          apply rest
          intro terminal rest
          apply rest
          intro leastPrime occurs
          cases (factorPrimeAtMember base evenLaw advance terminal leastPrime hm).isUnit_or_isUnit e with
          | inl u => exact ha ((factorUnitOne a).mp u)
          | inr u => exact nb ((factorUnitOne b).mp u)
    · constructor
      ·
        let : Decidable (p∣n) := cleanDvdDec p n
        apply Decidable.byContradiction
        intro bad
        apply Replay.exportedNegative
        intro app rest
        apply rest
        intro product rest
        apply rest
        intro member rest
        apply rest
        intro base rest
        apply rest
        intro evenLaw rest
        apply rest
        intro advance rest
        apply rest
        intro terminal rest
        apply rest
        intro leastPrime occurs
        exact bad (factorMemberDvdValue app product member hm)
      · exact factorMemberNonzero hm
  · intro h
    let : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec p (cleanPrimeFactorsList n)
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime occurs
    exact bad (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs h.2.2 h.1 h.2.1)`]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_primefactors_prime_dvd_'+key,dir=join(stage,id),sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
 mkdirSync(dir,{recursive:true}); for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean'])if(existsSync(join(stage,'scope_primefactors_prime_dvd_iff',f)))copyFileSync(join(stage,'scope_primefactors_prime_dvd_iff',f),join(dir,f));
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-clean-primefactors-prime-divisor',arithmeticStatement:'PA complete least-factor search, reverse factor product trace, product member divisor induction and Euclidean prime occurrence induction; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
