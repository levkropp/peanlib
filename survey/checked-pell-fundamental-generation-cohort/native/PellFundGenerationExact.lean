import PellFundGenerationNative
import PellFundGenerationPowProbe
import PellFundGenerationCompleteFormal
import Lean.Util.CollectAxioms
namespace Peanlib.PellFundGenerationExact
open Peanlib.CheckedPell Peanlib.PellFundNative Peanlib.PellZPowerSupport Peanlib.PellFundGenerationNative Peanlib.PellFundGenerationPowProbe
theorem checkedBundle : GBundle := Peanlib.PellFundGenerationCompleteFormal.exportedNegative
theorem exact : ∀ {d:Int} {a₁:Sol d}, Fund a₁ → ∀ {a:Sol d}, Int.lt 0 (sx a) → Int.le 0 (sy a) → ∃ n:Nat,a=underlyingPow a₁ n := fun {d} {a₁} h {a} hx hy => let ⟨n,e⟩ := @generate checkedBundle d a₁ a h hx hy; ⟨n,e.trans (cleanPowEq a₁ n)⟩
end Peanlib.PellFundGenerationExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Pell.IsFundamental.eq_pow_of_nonneg
  let proof := `Peanlib.PellFundGenerationExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellFundGenerationExact.exact
