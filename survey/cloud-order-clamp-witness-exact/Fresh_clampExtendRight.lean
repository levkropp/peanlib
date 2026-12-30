import ClampWitnessDraft
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
partial def sourceOccurs (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n::rest =>
    if seen.contains n then sourceOccurs env rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Set.IccExtend_of_right_le
  let proof := `Peanlib.CloudClampWitness.clampExtendRight
  let some (.thmInfo raw) := env.find? source | throwError "actual original source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved clean theorem missing"
  let reach := sourceOccurs env [proof]
  for bad in #[`Set.projIci_of_le,`Set.projIic_of_le,`Set.projIcc_of_le_left,`Set.projIcc_of_right_le,`Set.projIci_self,`Set.projIic_self,`Set.projIcc_left,`Set.projIcc_right,`Set.projIci_eq_self,`Set.projIic_eq_self,`Set.projIcc_eq_left,`Set.projIcc_eq_right,`Set.projIci_of_mem,`Set.projIic_of_mem,`Set.projIcc_of_mem,`Set.projIci_coe,`Set.projIic_coe,`Set.projIcc_val,`Set.projIci_surjective,`Set.projIic_surjective,`Set.projIcc_surjective,`Set.IciExtend_of_le,`Set.IicExtend_of_le,`Set.IccExtend_of_le_left,`Set.IccExtend_of_right_le,`Set.IciExtend_of_mem,`Set.IicExtend_of_mem,`Set.IccExtend_of_mem] do
    if reach.contains bad then throwError "opaque original source proof used: {bad}"
  for root in #[`Replay.verified,`Replay.arithmetic] do
    unless reach.contains root do throwError "actual PA root missing: {root}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps == #["propext","Quot.sound"] do throwError "raw original source axiom dependency mismatch"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let lv := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lv
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lv
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected actual whole original source conversion"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "kernel rejected original source typed assignment"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.CloudClampWitness.clampExtendRight
