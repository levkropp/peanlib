import GraphSupport
import Arithmetic
import Mathlib.Data.Nat.Digits.Defs
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {_b n : Nat}, n=n := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
