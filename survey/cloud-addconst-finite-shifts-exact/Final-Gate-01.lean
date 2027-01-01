import AddConstPort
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
  let source := `AddConstMapClass.map_nsmul_const
  unless source.toString == "AddConstMapClass.map_nsmul_const" do throwError "exact source identity mismatch"
  let proof := `Peanlib.CloudAddConst.nsmulConst
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`AddConstMapClass.map_add_nsmul,`AddConstMapClass.map_nsmul_const,`AddConstMapClass.map_add_nat',`AddConstMapClass.map_add_ofNat',`AddConstMapClass.map_nat',`AddConstMapClass.map_ofNat',`AddConstMapClass.map_add_nat,`AddConstMapClass.map_add_ofNat,`AddConstMapClass.map_nat,`AddConstMapClass.map_ofNat,`AddConstMapClass.map_nsmul_add,`AddConstMapClass.map_nat_add',`AddConstMapClass.map_ofNat_add',`AddConstMapClass.map_nat_add,`AddConstMapClass.map_ofNat_add,`AddConstMapClass.map_sub_nsmul,`AddConstMapClass.map_sub_const,`AddConstMapClass.map_add_zsmul,`AddConstMapClass.map_zsmul_const,`AddConstMapClass.map_sub_zsmul,`AddConstMapClass.map_sub_nat',`AddConstMapClass.map_sub_ofNat',`AddConstMapClass.map_add_int',`AddConstMapClass.map_sub_int',`AddConstMapClass.map_add_int,`AddConstMapClass.map_sub_int,`AddConstMapClass.map_zsmul_add,`AddConstMapClass.map_int_add',`AddConstMapClass.map_int_add] do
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
  addDecl (.thmDecl {name := `Peanlib.CloudAddConst.nsmulConstFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
  unless (← collectAxioms `Peanlib.CloudAddConst.nsmulConstFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
  IO.println (toJson rawDeps).compress

#print axioms Peanlib.CloudAddConst.nsmulConst
#print axioms Peanlib.CloudAddConst.nsmulConstFreshRaw
