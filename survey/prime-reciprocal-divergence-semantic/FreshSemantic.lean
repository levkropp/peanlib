import DivergenceSemantic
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
  let src := `not_summable_one_div_on_primes
  let eqName := `Peanlib.PrimeReciprocalDivergence.fullEquivalence
  let target := `Peanlib.PrimeReciprocalDivergence.coded
  let rawTo := `Peanlib.PrimeReciprocalDivergence.rawToCoded
  let codedTo := `Peanlib.PrimeReciprocalDivergence.codedToRaw
  let original := `Peanlib.PrimeReciprocalDivergence.original
  let some (.thmInfo raw) := env.find? src | throwError "actual raw theorem unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "semantic equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.PrimeReciprocalDivergence.RawTarget) | throwError "raw type mismatch"
  let codeType := mkConst `Peanlib.PrimeReciprocalDivergence.CodedTarget
  let equivType := mkApp2 (mkConst ``Iff) raw.type codeType
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "equivalence whole type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "typed iff assignment rejected"
  let rawToType ← mkArrow raw.type codeType
  let codedToType ← mkArrow codeType raw.type
  for (nm,ty) in [(rawTo,rawToType),(codedTo,codedToType),(original,raw.type)] do
    let some (.thmInfo c) := env.find? nm | throwError "direction or source proof unavailable"
    let .ok true := Kernel.isDefEq env {} ty c.type | throwError "whole type mismatch"
    let .ok _ := Kernel.check env {} (Expr.letE `assignment ty (mkConst nm) (.bvar 0) false) | throwError "typed assignment rejected"
  for forbidden in #[`not_summable_one_div_on_primes,`Nat.Primes.not_summable_one_div,`Nat.Primes.summable_rpow,`one_half_le_sum_primes_ge_one_div,`Nat.roughNumbersUpTo_card_le',`Nat.roughNumbersUpTo_card_le,`Nat.smoothNumbersUpTo_card_le] do
    for d in #[eqName,target,rawTo,codedTo,original] do
      if sourceOccurs env forbidden [d] then throwError "forbidden original theorem occurs transitively: {forbidden}"
  for cert in #[`DivergenceReplay.exportedNegative,`DivergenceReplay.verified] do
    unless sourceOccurs env cert [target] do throwError "actual unconditional PA export not reached"
    unless sourceOccurs env cert [original] do throwError "actual unconditional PA export not reached from original"
    for d in #[eqName,rawTo,codedTo] do
      if sourceOccurs env cert [d] then throwError "semantic direction improperly assumes closed PA theorem"
  let proofAxioms ← collectAxioms `DivergenceReplay.paProof
  unless proofAxioms.isEmpty do throwError "actual PA derivation object has host axioms"
  unless sourceOccurs env `DivergenceReplay.verified [`DivergenceReplay.paProof] do throwError "PA derivation does not reach checked certificate"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let rawToDeps := (← collectAxioms rawTo).map Name.toString
  let codedToDeps := (← collectAxioms codedTo).map Name.toString
  let originalDeps := (← collectAxioms original).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "coded theorem has host axioms"
  for ax in rawDeps ++ eqDeps ++ rawToDeps ++ codedToDeps ++ originalDeps do
    unless #["propext","Classical.choice","Quot.sound"].contains ax do throwError "unexpected host axiom"
  IO.println (toJson (rawDeps,eqDeps,rawToDeps,codedToDeps,originalDeps,codedDeps)).compress
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "Exact raw type, iff and both directions typed assignment; forbidden source proofs excluded; unconditional PA root reached and independent semantic comparison confirmed."
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"

#print axioms Peanlib.PrimeReciprocalDivergence.coded
#print axioms Peanlib.PrimeReciprocalDivergence.rawToCoded
#print axioms Peanlib.PrimeReciprocalDivergence.codedToRaw
#print axioms Peanlib.PrimeReciprocalDivergence.fullEquivalence
#print axioms Peanlib.PrimeReciprocalDivergence.original
#print axioms DivergenceReplay.paProof

