import Exact
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Nat.fastFib_eq
  let proof := `Peanlib.FastFibExact.exactFib
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  let some (.thmInfo view) := env.find? `Peanlib.FastFibExact.exactFib | throwError "view missing"
  let some (.thmInfo step) := env.find? `Peanlib.FastFibView.stepRep | throwError "PA doubling step missing"
  let some (.thmInfo go) := env.find? `Peanlib.FastFibView.fastGoRep | throwError "binary recursion invariant missing"
  let some (.thmInfo rep) := env.find? `Peanlib.FastFibView.fastRep | throwError "fast recursion graph missing"
  unless step.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA doubling export missing"
  unless go.value.getUsedConstants.contains `Peanlib.FastFibView.stepRep do throwError "PA step absent in recursive invariant"
  unless rep.value.getUsedConstants.contains `Peanlib.FastFibView.fastGoRep do throwError "recursive invariant absent in native fast graph"
  let some (.thmInfo aux) := env.find? `Peanlib.FastFibExact.exactAux | throwError "pair source proof missing"
  unless aux.value.getUsedConstants.contains `Peanlib.FastFibView.fastRep do throwError "native PA invariant missing"
  unless view.value.getUsedConstants.contains `Peanlib.FastFibExact.exactAux do throwError "pair source proof absent"
  if view.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  let deps ← collectAxioms proof
  unless deps.isEmpty do throwError "saved theorem has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact conversion"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FastFibExact.exactFib
