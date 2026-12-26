import RoughReciprocalFullSemantic
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none=>[]
        | some c=>c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.roughNumbersUpTo_card_le'
  let eqName := `Peanlib.RoughReciprocalFullSemantic.fullEquivalence
  let target := `Peanlib.RoughReciprocalFullGraph.codedFullRough
  let rawTo := `Peanlib.RoughReciprocalFullSemantic.rawToCoded
  let codedTo := `Peanlib.RoughReciprocalFullSemantic.codedToRaw
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.RoughReciprocalFullSemantic.RawFullTarget) | throwError "raw type mismatch"
  let codeType := mkConst `Peanlib.RoughReciprocalFullGraph.FullTarget
  let equivType := mkApp2 (mkConst ``Iff) raw.type codeType
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  let rawToType ← mkArrow raw.type codeType
  let codedToType ← mkArrow codeType raw.type
  for (nm,ty) in [(rawTo,rawToType),(codedTo,codedToType)] do
    let some (.thmInfo c) := env.find? nm | throwError "direction unavailable"
    let .ok true := Kernel.isDefEq env {} ty c.type | throwError "raw one-direction type mismatch"
    let .ok _ := Kernel.check env {} (Expr.letE `direction ty (mkConst nm) (.bvar 0) false) | throwError "raw one-direction typed assignment rejected"
  for forbidden in #[`one_half_le_sum_primes_ge_one_div,`Nat.smoothNumbersUpTo_card_le,`Nat.roughNumbersUpTo_card_le,`Nat.roughNumbersUpTo_card_le',`Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card,`not_summable_one_div_on_primes] do
    for decl in #[eqName,target,rawTo,codedTo] do
      if sourceOccurs env forbidden [decl] then throwError "original source proof occurs transitively"
  for cert in #[`Replay.exportedNegative] do
    unless sourceOccurs env cert [target] do throwError "actual PA certificate export not reached"
  for verified in #[`Replay.verified] do
    unless sourceOccurs env verified [target] do throwError "actual PA checked verification not reached"
  for decl in #[eqName,rawTo,codedTo] do
    if sourceOccurs env target [decl] then throwError "equivalence improperly assumes the closed coded theorem"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let eqDeps := (← collectAxioms eqName).map Name.toString
  let codedDeps := (← collectAxioms target).map Name.toString
  unless codedDeps.isEmpty do throwError "coded target has axiom dependencies"
  for ax in rawDeps ++ eqDeps do
    unless #["propext","Classical.choice","Quot.sound"].contains ax do throwError "unexpected host axiom"
  IO.println (toJson (rawDeps,eqDeps,codedDeps)).compress
  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"
  IO.println "opaque-inclusive type/value traversal confirms actual Replay.exportedNegative reached and complete direct main PA target verified; all six original source proof constants absent"
#print axioms Peanlib.RoughReciprocalFullSemantic.fullEquivalence
#print axioms Peanlib.RoughReciprocalFullGraph.codedFullRough
#print axioms Peanlib.RoughReciprocalFullSemantic.rawToCoded
#print axioms Peanlib.RoughReciprocalFullSemantic.codedToRaw
