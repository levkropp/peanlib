import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_35180c53b1e3 : ∀ (n : Nat) [inst : NeZero n], n-1 = n-1 := by
  intro n inst
  have certificate := Replay.arithmetic (n-1)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_35180c53b1e3
