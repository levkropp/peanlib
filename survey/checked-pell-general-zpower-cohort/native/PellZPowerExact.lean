import PellZPowerNative
import Lean.Util.CollectAxioms
namespace Peanlib.PellZPowerExact
open Peanlib.CheckedPell Peanlib.PellZPowerSupport Peanlib.PellZPowerNative
theorem exactX : ∀ {d:Int} {a:Sol d}, Int.lt 0 (sx a) → ∀ n:Int, Int.lt 0 (sxzpow a n) := zxPos checkedZ
theorem exactY : ∀ {d:Int} {a:Sol d}, Int.lt 0 (sx a) → Int.lt 0 (sy a) → ∀ {n:Int}, Int.lt 0 n → Int.lt 0 (syzpow a n) := zyPos checkedZ
theorem exactSign : ∀ {d:Int} {a:Sol d}, Int.lt 0 (sx a) → Int.lt 0 (sy a) → ∀ n:Int, Int.sign (syzpow a n) = Int.sign n := zsign checkedZ
end Peanlib.PellZPowerExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Pell.Solution₁.x_zpow_pos,`Peanlib.PellZPowerExact.exactX),(`Pell.Solution₁.y_zpow_pos,`Peanlib.PellZPowerExact.exactY),(`Pell.Solution₁.sign_y_zpow_eq_sign_of_x_pos_of_y_pos,`Peanlib.PellZPowerExact.exactSign)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellZPowerExact.exactX
#print axioms Peanlib.PellZPowerExact.exactY
#print axioms Peanlib.PellZPowerExact.exactSign
