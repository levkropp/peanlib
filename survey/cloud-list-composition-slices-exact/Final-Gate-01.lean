import CompositionSplitPort
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def exactDependencyClosure (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n::rest =>
    if seen.contains n then exactDependencyClosure env rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.toList)).getD []
      exactDependencyClosure env (next ++ rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_splitWrtCompositionAux
  unless source.toString == "List.length_splitWrtCompositionAux" do throwError "exact source identity mismatch"
  let proof := `Peanlib.CloudCompositionSplit.auxLength
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`List.splitWrtCompositionAux_cons,`List.length_splitWrtCompositionAux,`List.map_length_splitWrtCompositionAux,`List.flatten_splitWrtCompositionAux,`List.getElem_splitWrtCompositionAux] do
    if closure.contains forbidden then throwError "opaque-inclusive original source proof used"
  for n in [`Replay.verified,`Replay.exportedNegative] do
    unless closure.contains n do throwError "actual PA root missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let lv := raw.levelParams.map Level.param
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual source conversion"

  unless rawDeps.isEmpty do throwError "raw source unexpectedly has axioms"
  addDecl (.thmDecl {name := `Peanlib.CloudCompositionSplit.auxLengthFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
  unless (← collectAxioms `Peanlib.CloudCompositionSplit.auxLengthFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
  IO.println (toJson rawDeps).compress

#print axioms Peanlib.CloudCompositionSplit.auxLength
#print axioms Peanlib.CloudCompositionSplit.auxLengthFreshRaw
