import FloorExtra
import SqrtApprox
import Lean.Util.CollectAxioms
open Lean Elab Command
-- Traverse all declaration signatures and values, including opaque definitions.
private partial def containsSource (env : Environment) (source : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n :: ns =>
    if n == source then true
    else if seen.contains n then containsSource env source ns seen
    else
      let extra := match env.find? n with
        | some c => c.type.getUsedConstants.toList ++ (match c.value? (allowOpaque := true) with | some v => v.getUsedConstants.toList | none => [])
        | none => []
      containsSource env source (extra ++ ns) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  for (source, proof) in [(`Int.mod_nat_eq_sub_mul_floor_rat_div, `Peanlib.RatFloorExtra.mod_floor), (`Nat.coprime_sub_mul_floor_rat_div_of_coprime, `Peanlib.RatFloorExtra.coprime_floor), (`Nat.ratSqrt_nonneg, `Peanlib.RatSqrtApprox.nonneg)] do
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
    if containsSource env source clean.value.getUsedConstants.toList then throwError "opaque-inclusive excluded source dependency: {source}"
    unless containsSource env `Replay.arithmetic clean.value.getUsedConstants.toList do throwError "PA export missing"
    let proofDeps ← collectAxioms proof
    unless proofDeps.isEmpty do throwError "saved theorem not axiom-free: {proof} {proofDeps}"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected type conversion: {source}"
    let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment: {source}"
    if rawDeps.isEmpty then
      let checked := Name.str `Peanlib.RatFloorExtra ("checked_" ++ source.toString.replace "." "_")
      addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
      unless (← collectAxioms checked).isEmpty do throwError "raw exact assignment not axiom-free"
    IO.println ((toJson (source.toString, rawDeps)).compress)