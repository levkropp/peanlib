import GeomLipschitzPort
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
  let pbase := Name.num `_private.Mathlib.Algebra.Order.Ring.Abs 0
  let source := Name.str (Name.num `_private.Mathlib.Algebra.Order.Ring.Abs 0) "pow_sub_pow_eq_sub_mul_geomSum"
  unless source.toString == "_private.Mathlib.Algebra.Order.Ring.Abs.0.pow_sub_pow_eq_sub_mul_geomSum" do throwError "exact source identity mismatch"
  let proof := `Peanlib.CloudGeomLipschitz.powSubGeom
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [Name.str pbase "pow_sub_pow_eq_sub_mul_geomSum",Name.str pbase "abs_geomSum_le",`abs_pow_sub_pow_le] do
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
  unless rawDeps == #[] do throwError "unexpected raw dependencies"
  IO.println (toJson rawDeps).compress
  addDecl (.thmDecl {name := `Peanlib.CloudGeomLipschitz.powSubGeomFreshRaw,levelParams := raw.levelParams,type := raw.type,value := mkConst proof lv})
  unless (← collectAxioms `Peanlib.CloudGeomLipschitz.powSubGeomFreshRaw).isEmpty do throwError "fresh source proof has axioms"
#print axioms Peanlib.CloudGeomLipschitz.powSubGeom
#print axioms Peanlib.CloudGeomLipschitz.powSubGeomFreshRaw
