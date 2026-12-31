import PartrecEvalCompleteExact
import Lean.Util.CollectAxioms
open Lean Elab Command

partial def sourceOccurs (env : Environment) (src : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n = src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next ++ rest) (seen.insert n)

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.Partrec.Code.evaln_complete
  let proof := `Peanlib.SemanticUpgrade.PartrecEvalComplete.exact
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  for forbidden in [source, `Nat.Partrec.Code.evaln_sound, `Nat.Partrec.Code.evaln_mono, `Nat.Partrec.Code.evaln_bound, `Nat.Partrec.Code.eval_prec_zero, `Nat.Partrec.Code.eval_prec_succ] do
    if sourceOccurs env forbidden [proof] then throwError "opaque-inclusive original evaluation proof used: {forbidden}"
  for n in [`Replay.verified, `Replay.exportedNegative] do
    unless sourceOccurs env n [proof] do throwError "actual PA root missing: {n}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let lv := raw.levelParams.map Level.param
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "raw source dependency report mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual source conversion"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.SemanticUpgrade.PartrecEvalComplete.exact