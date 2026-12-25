import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinCountDownward
import Mathlib.Data.Fintype.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c48ab5365260 : ∀ {n:Nat} {j:Fin n} (p:Fin n→Prop) [DecidablePred p], (∀ i j:Fin n, j≤i → p i → p j) → (j.val<Peanlib.FinCountClean.count p ↔ p j) := by
  intro n j p inst hp
  have certificate := Replay.exportedNegative
  exact Peanlib.FinCountDownward.threshold certificate p j hp
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c48ab5365260
