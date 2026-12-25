import GraphSupport
import Arithmetic
import Mathlib.Algebra.Polynomial.Reverse
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ N : Nat, N=N := by
  intro x0
  have certificate := Replay.arithmetic x0
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
