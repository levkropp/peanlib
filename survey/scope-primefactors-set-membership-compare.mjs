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
const root=here(),stage=resolve(process.argv[2]),out=here('survey','finite-data','primefactors-set-membership')
const host='import Mathlib.Data.Nat.Digits.Defs\nimport Mathlib.Data.Nat.Factors\nimport Mathlib.NumberTheory.ArithmeticFunction.Misc\nimport Mathlib.Algebra.BigOperators.Group.List.Basic\nimport Replay\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeHorner.lean.inc')+'\n'+read('survey/ScopeListModPA.lean.inc')+'\n'+read('survey/ScopeHornerMod.lean.inc')+'\n'+read('survey/ScopeDigits.lean.inc')+'\n'+read('survey/ScopeDigitsInverse.lean.inc')+'\n'+read('survey/ScopeMinFacRoots.lean.inc')+'\n'+read('survey/ScopeMinFac.lean.inc')+'\n'+read('survey/ScopePrimeFactorsProduct.lean.inc')+'\n'+read('survey/ScopeDigitsBounds.lean.inc')+'\n'+read('survey/ScopePrimeFactorsLeast.lean.inc')+'\n'+read('survey/ScopePrimeFactorsMember.lean.inc')+'\n'+read('survey/ScopePrimeFactorsPrimeDvd.lean.inc')+'\n'+read('survey/ScopePrimeFactorsUnique.lean.inc')+'\n'+read('survey/ScopePrimeFactorsRecursion.lean.inc')+'\n'+read('survey/ScopeFactorScalarGateway.lean.inc')+'\n'+read('survey/ScopePrimeSetMembership.lean.inc')
const H='Peanlib.ScopeListSum.hornerNat',S='Peanlib.ScopeListSum.sumNat'
const cases=[
 [
  "mem",
  "mem_primeFactors",
  "∀ {n p : Nat}, (Peanlib.ScopeListSum.cleanPrimeSetMem n p ↔ Peanlib.ScopeListSum.factorPrime p ∧ p∣n ∧ n≠0)",
  "",
  "\n  intro n p\n  constructor\n  · intro h\n    constructor\n    · let : Decidable (factorPrime p) := Peanlib.FactorizationView.primeDecision p\n      apply Decidable.byContradiction\n      intro bad\n      apply Replay.exportedNegative\n      intro app rest\n      apply rest\n      intro product rest\n      apply rest\n      intro member rest\n      apply rest\n      intro base rest\n      apply rest\n      intro evenLaw rest\n      apply rest\n      intro advance rest\n      apply rest\n      intro terminal rest\n      apply rest\n      intro leastPrime rest\n      apply rest\n      intro occurs rest\n      apply rest\n      intro cancel rest\n      apply rest\n      intro z rest\n      apply rest\n      intro o rest\n      apply rest\n      intro q rest\n      apply rest\n      intro reflLaw rest\n      apply rest\n      intro memberLe dvdTrans\n      exact bad ((factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).1)\n    · constructor\n      · let : Decidable (p∣n) := cleanDvdDec p n\n        apply Decidable.byContradiction\n        intro bad\n        apply Replay.exportedNegative\n        intro app rest\n        apply rest\n        intro product rest\n        apply rest\n        intro member rest\n        apply rest\n        intro base rest\n        apply rest\n        intro evenLaw rest\n        apply rest\n        intro advance rest\n        apply rest\n        intro terminal rest\n        apply rest\n        intro leastPrime rest\n        apply rest\n        intro occurs rest\n        apply rest\n        intro cancel rest\n        apply rest\n        intro z rest\n        apply rest\n        intro o rest\n        apply rest\n        intro q rest\n        apply rest\n        intro reflLaw rest\n        apply rest\n        intro memberLe dvdTrans\n        exact bad ((factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).2.1)\n      · intro e\n        apply Replay.exportedNegative\n        intro app rest\n        apply rest\n        intro product rest\n        apply rest\n        intro member rest\n        apply rest\n        intro base rest\n        apply rest\n        intro evenLaw rest\n        apply rest\n        intro advance rest\n        apply rest\n        intro terminal rest\n        apply rest\n        intro leastPrime rest\n        apply rest\n        intro occurs rest\n        apply rest\n        intro cancel rest\n        apply rest\n        intro z rest\n        apply rest\n        intro o rest\n        apply rest\n        intro q rest\n        apply rest\n        intro reflLaw rest\n        apply rest\n        intro memberLe dvdTrans\n        exact (factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).2.2 e\n  · intro h\n    let : Decidable (cleanPrimeSetMem n p) := factorsMemDec p _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro memberLe dvdTrans\n    exact bad (factorSetMemberBack app product base evenLaw advance terminal leastPrime occurs h.2.2 h.1 h.2.1)"
 ],
 [
  "mem_nezero",
  "mem_primeFactors_of_ne_zero",
  "∀ {n p : Nat}, n≠0→(Peanlib.ScopeListSum.cleanPrimeSetMem n p ↔ Peanlib.ScopeListSum.factorPrime p ∧ p∣n)",
  "",
  "\n  intro n p hn\n  constructor\n  · intro h\n    constructor\n    · let : Decidable (factorPrime p) := Peanlib.FactorizationView.primeDecision p\n      apply Decidable.byContradiction\n      intro bad\n      apply Replay.exportedNegative\n      intro app rest\n      apply rest\n      intro product rest\n      apply rest\n      intro member rest\n      apply rest\n      intro base rest\n      apply rest\n      intro evenLaw rest\n      apply rest\n      intro advance rest\n      apply rest\n      intro terminal rest\n      apply rest\n      intro leastPrime rest\n      apply rest\n      intro occurs rest\n      apply rest\n      intro cancel rest\n      apply rest\n      intro z rest\n      apply rest\n      intro o rest\n      apply rest\n      intro q rest\n      apply rest\n      intro reflLaw rest\n      apply rest\n      intro memberLe dvdTrans\n      exact bad ((factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).1)\n    · let : Decidable (p∣n) := cleanDvdDec p n\n      apply Decidable.byContradiction\n      intro bad\n      apply Replay.exportedNegative\n      intro app rest\n      apply rest\n      intro product rest\n      apply rest\n      intro member rest\n      apply rest\n      intro base rest\n      apply rest\n      intro evenLaw rest\n      apply rest\n      intro advance rest\n      apply rest\n      intro terminal rest\n      apply rest\n      intro leastPrime rest\n      apply rest\n      intro occurs rest\n      apply rest\n      intro cancel rest\n      apply rest\n      intro z rest\n      apply rest\n      intro o rest\n      apply rest\n      intro q rest\n      apply rest\n      intro reflLaw rest\n      apply rest\n      intro memberLe dvdTrans\n      exact bad ((factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).2.1)\n  · intro h\n    let : Decidable (cleanPrimeSetMem n p) := factorsMemDec p _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro memberLe dvdTrans\n    exact bad (factorSetMemberBack app product base evenLaw advance terminal leastPrime occurs hn h.1 h.2)"
 ],
 [
  "prime_mem",
  "Prime.mem_primeFactors",
  "∀ {n p : Nat}, Peanlib.ScopeListSum.factorPrime p→p∣n→n≠0→Peanlib.ScopeListSum.cleanPrimeSetMem n p",
  "",
  "\n  intro n p hp hd hn\n  let : Decidable (cleanPrimeSetMem n p) := factorsMemDec p _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro memberLe dvdTrans\n  exact bad (factorSetMemberBack app product base evenLaw advance terminal leastPrime occurs hn hp hd)"
 ],
 [
  "prime_mem_instance",
  "Prime.mem_primeFactors'",
  "∀ {n p : Nat}, Peanlib.ScopeListSum.factorPrime p→p∣n→∀ [@NeZero Nat ⟨0⟩ n],Peanlib.ScopeListSum.cleanPrimeSetMem n p",
  "",
  "\n  intro n p hp hd inst\n  let : Decidable (cleanPrimeSetMem n p) := factorsMemDec p _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro memberLe dvdTrans\n  exact bad (factorSetMemberBack app product base evenLaw advance terminal leastPrime occurs inst.out hp hd)"
 ],
 [
  "prime_self",
  "Prime.mem_primeFactors_self",
  "∀ {p : Nat}, Peanlib.ScopeListSum.factorPrime p→Peanlib.ScopeListSum.cleanPrimeSetMem p p",
  "",
  "\n  intro p hp\n  let : Decidable (cleanPrimeSetMem p p) := factorsMemDec p _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro memberLe dvdTrans\n  exact bad (factorSetMemberBack app product base evenLaw advance terminal leastPrime occurs (Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p hp))) hp ⟨1,(Nat.mul_one p).symm⟩)"
 ],
 [
  "mono",
  "primeFactors_mono",
  "∀ {m n : Nat}, m∣n→n≠0→∀ {p : Nat},Peanlib.ScopeListSum.cleanPrimeSetMem m p→Peanlib.ScopeListSum.cleanPrimeSetMem n p",
  "",
  "\n  intro m n hd hn p h\n  let : Decidable (cleanPrimeSetMem n p) := factorsMemDec p _\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro memberLe dvdTrans\n  have old := factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h\n  have trans := setDvdValue (dvdTrans p m n (dvdGraphPA old.2.1) (dvdGraphPA hd))\n  exact bad (factorSetMemberBack app product base evenLaw advance terminal leastPrime occurs hn old.1 trans)"
 ],
 [
  "iff_list",
  "mem_primeFactors_iff_mem_primeFactorsList",
  "∀ {n p : Nat}, (Peanlib.ScopeListSum.cleanPrimeSetMem n p ↔ p∈Peanlib.ScopeListSum.cleanPrimeFactorsList n)",
  "",
  "\n  intro n p\n  constructor\n  · intro h\n    let : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec p _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro memberLe dvdTrans\n    have h' := factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h\n    exact bad (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs h'.2.2 h'.1 h'.2.1)\n  · intro h; exact (factorDedupMem p (cleanPrimeFactorsList n)).mpr h"
 ],
 [
  "prime_of",
  "prime_of_mem_primeFactors",
  "∀ {n p : Nat}, Peanlib.ScopeListSum.cleanPrimeSetMem n p→Peanlib.ScopeListSum.factorPrime p",
  "",
  "\n  intro n p h\n  let : Decidable (factorPrime p) := Peanlib.FactorizationView.primeDecision p\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro memberLe dvdTrans\n  exact bad ((factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).1)"
 ],
 [
  "dvd_of",
  "dvd_of_mem_primeFactors",
  "∀ {n p : Nat}, Peanlib.ScopeListSum.cleanPrimeSetMem n p→p∣n",
  "",
  "\n  intro n p h\n  let : Decidable (p∣n) := cleanDvdDec p n\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro memberLe dvdTrans\n  exact bad ((factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).2.1)"
 ],
 [
  "pos_of",
  "pos_of_mem_primeFactors",
  "∀ {n p : Nat}, Peanlib.ScopeListSum.cleanPrimeSetMem n p→0<p",
  "",
  "\n  intro n p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro memberLe dvdTrans\n  exact bad (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p (factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).1))"
 ],
 [
  "le_of",
  "le_of_mem_primeFactors",
  "∀ {n p : Nat}, Peanlib.ScopeListSum.cleanPrimeSetMem n p→p≤n",
  "",
  "\n  intro n p h\n  apply Decidable.byContradiction\n  intro bad\n  apply Replay.exportedNegative\n  intro app rest\n  apply rest\n  intro product rest\n  apply rest\n  intro member rest\n  apply rest\n  intro base rest\n  apply rest\n  intro evenLaw rest\n  apply rest\n  intro advance rest\n  apply rest\n  intro terminal rest\n  apply rest\n  intro leastPrime rest\n  apply rest\n  intro occurs rest\n  apply rest\n  intro cancel rest\n  apply rest\n  intro z rest\n  apply rest\n  intro o rest\n  apply rest\n  intro q rest\n  apply rest\n  intro reflLaw rest\n  apply rest\n  intro memberLe dvdTrans\n  exact bad (factorSetBound app product member memberLe h)"
 ],
 [
  "nonempty",
  "nonempty_primeFactors",
  "∀ {n : Nat}, ((∃ p : Nat,Peanlib.ScopeListSum.cleanPrimeSetMem n p) ↔ 1<n)",
  "",
  "\n  intro n\n  constructor\n  · intro ⟨p,h⟩\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro memberLe dvdTrans\n    exact bad (Nat.lt_of_lt_of_le (factorPrimeLower p (factorSetMemberFacts app product member base evenLaw advance terminal leastPrime h).1) (factorSetBound app product member memberLe h))\n  · intro hn\n    refine ⟨cleanMinFac n,?_⟩\n    let : Decidable (cleanPrimeSetMem n (cleanMinFac n)) := factorsMemDec _ _\n    apply Decidable.byContradiction\n    intro bad\n    apply Replay.exportedNegative\n    intro app rest\n    apply rest\n    intro product rest\n    apply rest\n    intro member rest\n    apply rest\n    intro base rest\n    apply rest\n    intro evenLaw rest\n    apply rest\n    intro advance rest\n    apply rest\n    intro terminal rest\n    apply rest\n    intro leastPrime rest\n    apply rest\n    intro occurs rest\n    apply rest\n    intro cancel rest\n    apply rest\n    intro z rest\n    apply rest\n    intro o rest\n    apply rest\n    intro q rest\n    apply rest\n    intro reflLaw rest\n    apply rest\n    intro memberLe dvdTrans\n    exact bad (factorSetNonemptyFromLive q n hn)"
 ]
]
const selected=cases.filter(c=>process.argv.length<4||process.argv.slice(3).includes(c[0]))
const mathlib=environment(checkout(),false),stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},catalogue=loadCatalog()
const batchDir=join(stage,'batch-'+selected.map(c=>c[0]).join('_'))
mkdirSync(batchDir,{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Replay.olean','Arithmetic.lean','arithmetic.json'])if(existsSync(join(stage,'scope_primefactors_set_membership',f)))copyFileSync(join(stage,'scope_primefactors_set_membership',f),join(batchDir,f))
const proofNames=selected.map(c=>'Peanlib.ScopeListSum.digits_exact_'+c[0])
const comparison=host+'\nnamespace Peanlib.ScopeListSum\n'+selected.map(([key,source,type,literal,body])=>'theorem digits_exact_'+key+' : '+type+' := by'+body+'\n').join('\n')+'\nend Peanlib.ScopeListSum\n'+proofNames.map(p=>'#print axioms '+p+'\n').join('')
const env={...mathlib,LEAN_PATH:batchDir+delimiter+mathlib.LEAN_PATH}
const lean=(args,env)=>run('lean',args,{cwd:batchDir,env})
writeFileSync(join(batchDir,'FiniteExact.lean'),comparison)
if(!existsSync(join(batchDir,'Replay.olean')))lean(['--root=.','-o','Replay.olean','Replay.lean'],stock)
assert.equal(lean(['--root=.','-o','FiniteExact.olean','FiniteExact.lean'],env),expectedLog(proofNames))
let rejected=0
for(const [key,source,type,literal,body] of selected){
 const id='scope_primefactors_set_membership_'+key,dir=batchDir,sourceName='Nat.'+source,proof='Peanlib.ScopeListSum.digits_exact_'+key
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
 const entry={source:sourceName,sourceKind:'theorem',encodingRoute:'finite-data-primefactors-set-membership',arithmeticStatement:'PA least-factor search, finite reverse factor-product trace, prime divisor membership equivalence, uniqueness and factor list cardinality; realized by exact scalar membership in the deduplicated factor list. See the immutable task and standalone negative PA export for the exact arithmetic formula.',bridge:proof,bridgeFile:rel('FiniteExact.lean'),bridgeSHA256:sha(comparison),bridgeKernelChecked:true,bridgeAxioms:[],paCertificate:{evidence_path:rel('evidence.json'),task_sha256:rec.sha256.task,proof_sha256:rec.sha256.proof,replay_sha256:rec.sha256.replay,zero_axiom_declarations:rec.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exactImport}}
 entry.mathlibTypeAxioms=rawDeps; exactImport.source_type_axioms=rawDeps;
 if(normalized){Object.assign(entry,{normalized:true,mathlibTypeAxioms:rawDeps,normalizedType:type});writeFileSync(join(dest,'ExactImport.log'),report);Object.assign(exactImport,{normalized:true,source_type_axioms:rawDeps,normalized_type:type,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:rel('ExactImport.log'),fresh_import_report_sha256:sha(report)})}
 writeFileSync(join(out,'evidence-fragment-'+key+'.json'),pretty(entry))
 console.log(sourceName+' exact; raw type deps '+JSON.stringify(rawDeps)+'; saved theorem axioms=[]; fresh typed assignment checked')
 }catch(error){rejected++;console.log(sourceName+' rejected: '+error.message)}
}
if(rejected)process.exitCode=1
