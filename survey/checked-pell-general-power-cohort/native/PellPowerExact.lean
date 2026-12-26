import PellPowerNativeGraph
import Lean.Util.CollectAxioms
namespace Peanlib.PellPowerExact
open Peanlib.CheckedPell Peanlib.PellPowerNativeGraph
theorem exactX : ∀ {d : Int} {a : Sol d}, Int.lt 0 (sx a) → ∀ n : Nat, Int.lt 0 (sxpow a n) := powXPos
theorem exactY : ∀ {d : Int} {a : Sol d}, Int.lt 0 (sx a) → Int.lt 0 (sy a) → ∀ n : Nat, Int.lt 0 (sypow a n.succ) := powYPos
end Peanlib.PellPowerExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Pell.Solution₁.x_pow_pos,`Peanlib.PellPowerExact.exactX),(`Pell.Solution₁.y_pow_succ_pos,`Peanlib.PellPowerExact.exactY)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellPowerExact.exactX
#print axioms Peanlib.PellPowerExact.exactY
