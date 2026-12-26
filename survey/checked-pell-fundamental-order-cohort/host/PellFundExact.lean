import PellFundNative
import PellFundBasicReplay
import PellFundOrderReplay
import Lean.Util.CollectAxioms
namespace Peanlib.PellFundExact
open Peanlib.CheckedPell Peanlib.PellFundNative
theorem checkedBasic : Basic := PellFundBasicReplay.exportedNegative
theorem checkedOrder : Order := PellFundOrderReplay.exportedNegative
theorem exactX : ∀ {d:Int} {a:Sol d}, Fund a → Int.lt 0 (sx a) := xPos checkedBasic
theorem exactD : ∀ {d:Int} {a:Sol d}, Fund a → Int.lt 0 d := dPos checkedBasic
theorem exactNS : ∀ {d:Int} {a:Sol d}, Fund a → ¬CleanSquare d := dNonSquare checkedBasic
theorem exactXLe : ∀ {d:Int} {a₁:Sol d}, Fund a₁ → ∀ {a:Sol d}, Int.lt 1 (sx a) → Int.le (sx a₁) (sx a) := fun {d} {a₁} h {a} hb => @xLe checkedBasic d a₁ a h hb
theorem exactYLe : ∀ {d:Int} {a₁:Sol d}, Fund a₁ → ∀ {a:Sol d}, Int.lt 1 (sx a) → Int.lt 0 (sy a) → Int.le (sy a₁) (sy a) := fun {d} {a₁} h {a} hb hy => @yLe checkedOrder d a₁ a h hb hy
theorem exactUnique : ∀ {d:Int} {a b:Sol d}, Fund a → Fund b → a=b := unique checkedOrder
end Peanlib.PellFundExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Pell.IsFundamental.x_pos,`Peanlib.PellFundExact.exactX),
      (`Pell.IsFundamental.d_pos,`Peanlib.PellFundExact.exactD),
      (`Pell.IsFundamental.d_nonsquare,`Peanlib.PellFundExact.exactNS),
      (`Pell.IsFundamental.x_le_x,`Peanlib.PellFundExact.exactXLe),
      (`Pell.IsFundamental.y_le_y,`Peanlib.PellFundExact.exactYLe),
      (`Pell.IsFundamental.subsingleton,`Peanlib.PellFundExact.exactUnique)] do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellFundExact.exactX
#print axioms Peanlib.PellFundExact.exactD
#print axioms Peanlib.PellFundExact.exactNS
#print axioms Peanlib.PellFundExact.exactXLe
#print axioms Peanlib.PellFundExact.exactYLe
#print axioms Peanlib.PellFundExact.exactUnique
