import FinRotateSupportSemantic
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
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `cycleType_finRotate_of_le
  let eqName := `Peanlib.FinRotateSupportSemantic.cycleTypeLeEquivalence
  let target := `Peanlib.FinRotateSupportSemantic.codedCycleTypeLe
  let rawTo := `Peanlib.FinRotateSupportSemantic.cycleTypeLeRawToCoded
  let codedTo := `Peanlib.FinRotateSupportSemantic.cycleTypeLeCodedToRaw
  let some (.thmInfo raw) := env.find? src | throwError "actual raw source unavailable"
  let some (.thmInfo eq) := env.find? eqName | throwError "equivalence unavailable"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.FinRotateSupportSemantic.RawCycleTypeLe) | throwError "raw type mismatch"
  let equivType := mkApp2 (mkConst ``Iff) raw.type (mkConst `Peanlib.FinRotateSupportSemantic.CodedCycleTypeLe)
  let .ok true := Kernel.isDefEq env {} equivType eq.type | throwError "raw equivalence type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked equivType (mkConst eqName) (.bvar 0) false) | throwError "raw equivalence typed assignment rejected"
  for forbidden in #[`support_finRotate,`support_finRotate_of_le,`cycleType_finRotate,`cycleType_finRotate_of_le,`isCycle_finRotate,`isCycle_finRotate_of_le,`Fin.isCycle_cycleRange,`Fin.isCycle_cycleIcc] do
    for decl in #[eqName,target,rawTo,codedTo] do
      if sourceOccurs env forbidden [decl] then throwError "original source proof occurs transitively"
  unless sourceOccurs env `Replay.exportedNegative [target] do throwError "actual PA certificate export not reached"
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
  IO.println "opaque-inclusive type/value traversal confirms actual Replay.exportedNegative reached and all eight original source proof constants absent"
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeLeEquivalence
#print axioms Peanlib.FinRotateSupportSemantic.codedCycleTypeLe
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeLeRawToCoded
#print axioms Peanlib.FinRotateSupportSemantic.cycleTypeLeCodedToRaw
