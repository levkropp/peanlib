import PellFullSignedGenerationNative
import PellFullSignedGenerationCompleteFormal
import Lean.Util.CollectAxioms
namespace Peanlib.PellFullSignedGenerationExact
open Peanlib.CheckedPell Peanlib.PellFundNative Peanlib.PellZPowerSupport Peanlib.PellPositiveVariantNative Peanlib.PellFullSignedGenerationNative
theorem checked : SBundle := Peanlib.PellFullSignedGenerationCompleteFormal.exportedNegative
theorem exact : ∀ {d:Int} {a₁:Sol d}, Fund a₁ → ∀ a:Sol d, ∃ n:Int,a=szpow a₁ n ∨ a=sneg (szpow a₁ n) := signedGenerate checked
end Peanlib.PellFullSignedGenerationExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Pell.IsFundamental.eq_zpow_or_neg_zpow
  let proof := `Peanlib.PellFullSignedGenerationExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source {source}"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved {proof}"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch {source}"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms {proof}"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.PellFullSignedGenerationExact.exact
