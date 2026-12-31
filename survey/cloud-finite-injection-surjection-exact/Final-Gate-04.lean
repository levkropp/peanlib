import FiniteEndomapPort
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
partial def sourceOccurs (env : Environment) (src : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Finite.injective_iff_surjective_of_equiv
  let proof := `Peanlib.CloudFiniteEndomap.finiteEquivInjIffSurj
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if sourceOccurs env source [proof] then throwError "opaque-inclusive original proof used"
  for n in [`Replay.verified, `Replay.exportedNegative] do
    unless sourceOccurs env n [proof] do throwError "actual PA root missing: {n}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.isEmpty do throwError "raw source unexpectedly has axioms"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected actual source conversion"
  addDecl (.thmDecl {name := `Peanlib.CloudFiniteEndomap.finiteEquivInjIffSurjFreshRaw, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.CloudFiniteEndomap.finiteEquivInjIffSurjFreshRaw).isEmpty do throwError "fresh raw declaration depends on an axiom"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudFiniteEndomap.finiteEquivInjIffSurj
#print axioms Peanlib.CloudFiniteEndomap.finiteEquivInjIffSurjFreshRaw
