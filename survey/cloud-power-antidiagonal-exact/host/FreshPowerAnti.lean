import PowAntiPort
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0
partial def reaches (env : Environment) (target : Name) (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | []=>false
  | n::rest=> if n=target then true
    else if seen.contains n then reaches env target rest seen
    else
      let next := match env.find? n with
      | none=>[]
      | some c=>c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque:=true)).map (fun v=>v.getUsedConstants.toList)).getD []
      reaches env target (next++rest) (seen.insert n)
run_cmd do
  let env ← getEnv
  let source := `Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow
  let proof := `Peanlib.PowerAnti.powAntiSubset
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  if reaches env source clean.value.getUsedConstants.toList then throwError "original proof used"
  for root in [`Replay.exportedNegative,`Replay.verified,`AntiPAReplay.verified] do
    unless reaches env root clean.value.getUsedConstants.toList do throwError m!"actual PA root absent {root}"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  unless raw.levelParams.isEmpty && clean.levelParams.isEmpty do throwError "unexpected universe parameters"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "full original type mismatch"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh native typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.PowerAnti.powAntiSubset
