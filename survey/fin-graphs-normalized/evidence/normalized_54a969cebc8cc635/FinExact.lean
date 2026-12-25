import GraphSupport
import Arithmetic
import Mathlib.Algebra.Group.Nat.Defs
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ (m n : Nat), m*n=m*n := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
