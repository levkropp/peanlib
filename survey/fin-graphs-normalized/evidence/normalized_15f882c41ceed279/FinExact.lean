import GraphSupport
import Arithmetic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {x : Nat}, x=x := by
  intro x0
  have certificate := Replay.arithmetic x0
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
