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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','primefactors-sorted')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Factors\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeMinFacRoots.lean.inc')+'\n'+read('survey/ScopeMinFac.lean.inc')+'\n'+read('survey/ScopePrimeFactorsProduct.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopePrimeFactorsLeast.lean.inc')+'\n'+read('survey/ScopePrimeFactorsSorted.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 ["chain","isChain_primeFactorsList",`∀ (n : Nat), (Peanlib.ScopeListSum.cleanPrimeFactorsList n).IsChain (·≤·)`, ``, `
  intro n
  apply chainFromRead
  intro i hi
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro next rest
  exact bad (factorReadOrder app base evenLaw advance terminal next rest n i (i+1) (Nat.lt_succ_self _) hi)`],
 ["chain_two","isChain_two_cons_primeFactorsList",`∀ (n : Nat), (2::Peanlib.ScopeListSum.cleanPrimeFactorsList n).IsChain (·≤·)`, ``, `
  intro n
  apply chainFromRead
  intro i hi
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro next rest
  cases i with
  | zero =>
    have live : 0<(cleanPrimeFactorsList n).length := Nat.lt_of_succ_lt_succ hi
    exact bad (Eq.mpr (congrArg (Nat.le 2) (factorDigit n 0 live)) (cleanMinFacLower _ (factorScanLive n 0 live)))
  | succ i =>
    exact bad (factorReadOrder app base evenLaw advance terminal next rest n i (i+1) (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ hi))`],
 ["chain_cons","isChain_cons_primeFactorsList",`∀ {n a : Nat}, (∀ p : Nat, Peanlib.ScopeListSum.factorPrime p → p∣n → a≤p) → (a::Peanlib.ScopeListSum.cleanPrimeFactorsList n).IsChain (·≤·)`, ``, `
  intro n a ha
  apply chainFromRead
  intro i hi
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro next rest
  apply rest
  intro sorted leastPrime
  cases i with
  | zero =>
    have live : 0<(cleanPrimeFactorsList n).length := Nat.lt_of_succ_lt_succ hi
    have least := minFacLeastValue base evenLaw advance terminal n (factorScanLive n 0 live)
    have pm := primePAValue _ (leastPrime n _ least)
    exact bad (Eq.mpr (congrArg (Nat.le a) (factorDigit n 0 live)) (ha (cleanMinFac n) pm (cleanMinFacDvd n)))
  | succ i =>
    exact bad (factorReadOrder app base evenLaw advance terminal next sorted n i (i+1) (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ hi))`],
 ["sorted","primeFactorsList_sorted",`∀ (n : Nat) {i j : Fin (Peanlib.ScopeListSum.cleanPrimeFactorsList n).length}, i.val≤j.val → (Peanlib.ScopeListSum.cleanPrimeFactorsList n).get i≤(Peanlib.ScopeListSum.cleanPrimeFactorsList n).get j`, ``, `
  intro n i j h
  by_cases e : i.val=j.val
  · have ij : i=j := by cases i; cases j; cases e; rfl
    cases ij; exact Nat.le_refl _
  · have ltij := Nat.lt_of_le_of_ne h e
    apply Decidable.byContradiction
    intro bad
    
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro next rest
    have p := factorReadOrder app base evenLaw advance terminal next rest n i.val j.val ltij j.isLt
    exact bad (Eq.mp (congrArg₂ Nat.le (readNatGetClean (cleanPrimeFactorsList n) i) (readNatGetClean (cleanPrimeFactorsList n) j)) p)`]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
for(const [key,source,type,literal,body] of selected){
 const id='scope_primefactors_sorted_'+key,dir=join(stage,id),sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
 mkdirSync(dir,{recursive:true}); for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean'])if(existsSync(join(stage,key==='chain_cons'?'scope_primefactors_sorted_cons':'scope_primefactors_sorted',f)))copyFileSync(join(stage,key==='chain_cons'?'scope_primefactors_sorted_cons':'scope_primefactors_sorted',f),join(dir,f));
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-clean-primefactors-sorted',arithmeticStatement:'PA least-factor trial search, adjacent quotient/least divisor ordering and full arbitrary finite sorted trace induction; see the immutable task and negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
}
