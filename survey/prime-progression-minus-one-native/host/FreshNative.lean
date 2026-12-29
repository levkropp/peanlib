import ProgressionNative
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env : Environment) (src : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v => v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let t3 ← Term.elabTerm (← `(Function.Surjective (Nat.count (fun p : Nat => p.Prime ∧ p ≡ 2 [MOD 3])))) none
  let t4 ← Term.elabTerm (← `(Function.Surjective (Nat.count (fun p : Nat => p.Prime ∧ p ≡ 3 [MOD 4])))) none
  let t6 ← Term.elabTerm (← `(Function.Surjective (Nat.count (fun p : Nat => p.Prime ∧ p ≡ 5 [MOD 6])))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let rawTargets ← #[t3,t4,t6].mapM instantiateMVars
  let rawProofs := #[`Peanlib.PrimeProgressionNative.count_mod_three_two_surjective,`Peanlib.PrimeProgressionNative.count_mod_four_three_surjective,`Peanlib.PrimeProgressionNative.count_mod_six_five_surjective]
  let coded := #[`Peanlib.PrimeProgressionNative.coded3,`Peanlib.PrimeProgressionNative.coded4,`Peanlib.PrimeProgressionNative.coded6]
  let eqs := #[`Peanlib.PrimeProgressionNative.equiv3,`Peanlib.PrimeProgressionNative.equiv4,`Peanlib.PrimeProgressionNative.equiv6]
  for i in [0:3] do
    let rawType := rawTargets[i]!
    let some (.thmInfo r) := env.find? rawProofs[i]! | throwError "specialization missing"
    let .ok true := Kernel.isDefEq env {} rawType r.type | throwError "literal Nat.count specialization mismatch"
    let .ok _ := Kernel.check env {} (Expr.letE `proof rawType (mkConst rawProofs[i]!) (.bvar 0) false) | throwError "literal typed assignment failed"
    let some (.thmInfo c) := env.find? coded[i]! | throwError "coded specialization missing"
    let equivType := mkApp2 (mkConst ``Iff) rawType c.type
    let some (.thmInfo e) := env.find? eqs[i]! | throwError "semantic equivalence unavailable"
    let .ok true := Kernel.isDefEq env {} equivType e.type | throwError "semantic full type mismatch"
    let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqs[i]!) (.bvar 0) false) | throwError "fresh iff typed assignment failed"
    for cert in #[`CountReplay.exportedNegative,`CountReplay.verified] do
      unless sourceOccurs env cert [coded[i]!] do throwError "coded specialization missing final PA root"
      unless sourceOccurs env cert [rawProofs[i]!] do throwError "native specialization missing final PA root"
      if sourceOccurs env cert [eqs[i]!] then throwError "semantic comparator uses the closed PA answer"
    unless sourceOccurs env `Replay.verified [eqs[i]!] do throwError "independent beta append PA root missing"
    for bad in #[`Nat.forall_exists_prime_gt_and_modEq,`Nat.forall_exists_prime_gt_and_zmodEq,`Nat.forall_exists_prime_gt_and_eq_mod,`Nat.infinite_setOfPred_prime_and_eq_mod,`Nat.frequently_atTop_prime_and_modEq,`Nat.infinite_setOfPred_prime_and_modEq,`Nat.exists_prime_gt_modEq_one] do
      for n in #[coded[i]!,rawProofs[i]!,eqs[i]!] do
        if sourceOccurs env bad [n] then throwError "forbidden original theorem reaches specialization: {bad}"
    let cA ← collectAxioms coded[i]!
    unless cA.isEmpty do throwError "closed coded PA specialization depends on axioms"
    let rA := (← collectAxioms rawProofs[i]!).map Name.toString
    let eA := (← collectAxioms eqs[i]!).map Name.toString
    for a in rA++eA do
      unless #["propext","Classical.choice","Quot.sound"].contains a do throwError "unexpected host axiom"
    IO.println (toJson (rawProofs[i]!.toString,rA,eA,cA.map Name.toString)).compress
  for p in #[`CountReplay.paProof,`Replay.paProof] do
    let ax ← collectAxioms p
    unless ax.isEmpty do throwError "PA derivation wrapper has axiom dependencies"
  IO.println "fresh full literal Nat.count specializations and iff assignments; opaque-inclusive general theorem exclusion; exact PA root and independent append root confirmed"

