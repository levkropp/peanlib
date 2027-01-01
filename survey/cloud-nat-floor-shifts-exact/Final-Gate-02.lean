import FloorShiftPort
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
  let source := `Nat.floor_add_ofNat
  unless source.toString == "Nat.floor_add_ofNat" do throwError "exact source identity mismatch"
  let proof := `Peanlib.CloudFloorShift.floorAddOfNat
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`Nat.floor_add_natCast,`Nat.floor_add_one,`Nat.floor_add_ofNat,`Nat.ceil_add_natCast,`Nat.ceil_add_one,`Nat.ceil_add_ofNat,`Nat.ceil_add_le,`Nat.ceil_lt_add_one,`Nat.floor_sub_natCast,`Nat.floor_sub_one,`Nat.floor_sub_ofNat,`Nat.ceil_sub_natCast,`Nat.ceil_sub_one,`Nat.ceil_sub_ofNat] do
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
  unless rawDeps == #["propext"] do throwError "unexpected raw dependencies"
  IO.println (toJson rawDeps).compress
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
#print axioms Peanlib.CloudFloorShift.floorAddOfNat
