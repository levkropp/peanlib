import BinPowerPort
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
  let source := `nsmulBinRec_succ
  let proof := `Peanlib.CloudBinaryPower.exactAddSucc
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`npowBinRec.go_spec, `npowBinRec_succ, `nsmulBinRec.go_spec, `nsmulBinRec_succ] do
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
  unless rawDeps == #["propext","Quot.sound"] do throwError "unexpected original type dependencies"
  if rawDeps.isEmpty then
    addDecl (.thmDecl {name := `Peanlib.CloudBinaryPower.exactAddSuccFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
    unless (← collectAxioms `Peanlib.CloudBinaryPower.exactAddSuccFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
  else
    let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (mkConst proof lv) (.bvar 0) false) | throwError "fresh normalized typed assignment rejected"
#print axioms Peanlib.CloudBinaryPower.exactAddSucc
