import AdditiveInfiniteOrderPort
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
  let source := `AddRightCancelMonoid.infinite_not_isOfFinAddOrder
  let proof := `Peanlib.CloudInfiniteAddOrder.infiniteRight
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`infinite_not_isOfFinOrder, `RightCancelMonoid.infinite_not_isOfFinOrder, `infinite_not_isOfFinAddOrder, `AddRightCancelMonoid.infinite_not_isOfFinAddOrder, `Fin.le_of_injective, `injective_pow_iff_not_isOfFinOrder, `isOfFinOrder_iff_pow_eq_one, `isOfFinAddOrder_iff_nsmul_eq_zero, `RightCancelMonoid.injective_pow_iff_not_isOfFinOrder, `AddRightCancelMonoid.injective_nsmul_iff_not_isOfFinAddOrder] do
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
  IO.println (toJson rawDeps).compress
  unless rawDeps.isEmpty do throwError "raw source type acquired dependencies"
  addDecl (.thmDecl {name := `Peanlib.CloudInfiniteAddOrder.infiniteRightFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
  unless (← collectAxioms `Peanlib.CloudInfiniteAddOrder.infiniteRightFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
#print axioms Peanlib.CloudInfiniteAddOrder.infiniteRight
#print axioms Peanlib.CloudInfiniteAddOrder.infiniteRightFreshRaw
