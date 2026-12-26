import PellPositiveVariantNative
import PellPositiveVariantReplay
import Lean.Util.CollectAxioms
namespace Peanlib.PellPositiveVariantExact
open Peanlib.CheckedPell Peanlib.PellPositiveVariantNative
theorem checked : VP := PellPositiveVariantReplay.exportedNegative
theorem exact : ∀ {d:Int}, Int.lt 0 d → ∀ a:Sol d, ∃ b:Sol d, Int.lt 0 (sx b) ∧ Int.le 0 (sy b) ∧ Variants a b := variant checked
end Peanlib.PellPositiveVariantExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Pell.Solution₁.exists_pos_variant
  let proof := `Peanlib.PellPositiveVariantExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellPositiveVariantExact.exact
