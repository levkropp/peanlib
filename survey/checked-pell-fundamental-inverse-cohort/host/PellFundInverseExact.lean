import PellFundInverseNative
import PellFundInverseBasicReplay
import PellFundInverseOrderReplay
import Lean.Util.CollectAxioms
namespace Peanlib.PellFundInverseExact
open Peanlib.CheckedPell Peanlib.PellZPowerSupport Peanlib.PellFundNative Peanlib.PellFundInverseNative
theorem checkedBasic : IC1 := PellFundInverseBasicReplay.exportedNegative
theorem checkedOrder : IC2 := PellFundInverseOrderReplay.exportedNegative
theorem exactCross : ∀ {d:Int} {a₁:Sol d}, Fund a₁ → ∀ {a:Sol d}, Int.lt 1 (sx a) → Int.lt 0 (sy a) → Int.le (sx a*sy a₁) (sy a*sx a₁) := fun {d} {a₁} h {a} hx hy => @cross checkedBasic d a₁ a h hx hy
theorem exactY : ∀ {d:Int} {a₁:Sol d}, Fund a₁ → ∀ {a:Sol d}, Int.lt 1 (sx a) → Int.lt 0 (sy a) → Int.le 0 (sy (smul a (sinv a₁))) := fun {d} {a₁} h {a} hx hy => @invY checkedBasic d a₁ a h hx hy
theorem exactX : ∀ {d:Int} {a₁:Sol d}, Fund a₁ → ∀ {a:Sol d}, Int.lt 1 (sx a) → Int.lt 0 (sy a) → Int.lt 0 (sx (smul a (sinv a₁))) := fun {d} {a₁} h {a} hx hy => @invX checkedOrder d a₁ a h hx hy
theorem exactXLt : ∀ {d:Int} {a₁:Sol d}, Fund a₁ → ∀ {a:Sol d}, Int.lt 1 (sx a) → Int.lt 0 (sy a) → Int.lt (sx (smul a (sinv a₁))) (sx a) := fun {d} {a₁} h {a} hx hy => @invXLt checkedOrder d a₁ a h hx hy
end Peanlib.PellFundInverseExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Pell.IsFundamental.x_mul_y_le_y_mul_x,`Peanlib.PellFundInverseExact.exactCross),
      (`Pell.IsFundamental.mul_inv_y_nonneg,`Peanlib.PellFundInverseExact.exactY),
      (`Pell.IsFundamental.mul_inv_x_pos,`Peanlib.PellFundInverseExact.exactX),
      (`Pell.IsFundamental.mul_inv_x_lt_x,`Peanlib.PellFundInverseExact.exactXLt)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellFundInverseExact.exactCross
#print axioms Peanlib.PellFundInverseExact.exactY
#print axioms Peanlib.PellFundInverseExact.exactX
#print axioms Peanlib.PellFundInverseExact.exactXLt
