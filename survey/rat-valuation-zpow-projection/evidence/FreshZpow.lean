import ExactZpow
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def dependency (env : Environment) (target : Name) (seen : NameSet) (queue : List Name) : Bool :=
  match queue with
  | [] => false
  | n :: ns =>
    if n == target then true
    else if seen.contains n then dependency env target seen ns
    else
      match env.find? n |>.bind (fun i => i.value? true) with
      | some v => dependency env target (seen.insert n) (v.getUsedConstants.toList ++ ns)
      | none => dependency env target (seen.insert n) ns
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `padicValRat.zpow
  let proof := `Peanlib.RatValuation.zpowExact
  let some (.thmInfo raw) := env.find? source | throwError "missing source declaration"
  let some (.thmInfo clean) := env.find? proof | throwError "missing saved theorem"
  let some (.thmInfo graph) := env.find? `Peanlib.Structural.original | throwError "missing natural PA interpretation"
  unless graph.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let some (.thmInfo power) := env.find? `Peanlib.RatValuation.powExact | throwError "missing checked power theorem"
  let some (.thmInfo cp) := env.find? `Peanlib.Checked.CoprimePowBridge.original | throwError "missing coprime PA theorem"
  unless clean.value.getUsedConstants.contains `Peanlib.RatValuation.powExact && power.value.getUsedConstants.contains `Peanlib.Structural.original && cp.value.getUsedConstants.contains `Peanlib.Checked.CoprimePowLeft.exportedNegative do throwError "PA proof dependency missing"
  let some (.defnInfo zpowDef) := env.find? `Peanlib.RatValuation.rzpow | throwError "missing normalized zpow data"
  let some (.defnInfo powDef) := env.find? `Peanlib.RatValuation.rpow | throwError "missing normalized power data"
  let some (.thmInfo coprime) := env.find? `Peanlib.RatValuation.coprimePower | throwError "missing coprime power witness"
  unless clean.type.getUsedConstants.contains `Peanlib.RatValuation.rzpow && zpowDef.value.getUsedConstants.contains `Peanlib.RatValuation.rpow && dependency env `Peanlib.RatValuation.coprimePower {} powDef.value.getUsedConstants.toList && coprime.value.getUsedConstants.contains `Peanlib.Checked.CoprimePowBridge.original do throwError "missing proof-carrying normalized power dependency"
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact source type"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.RatValuation.zpowExact
