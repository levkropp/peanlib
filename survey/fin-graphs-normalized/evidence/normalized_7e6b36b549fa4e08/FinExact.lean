import GraphSupport
import Arithmetic
import Mathlib.Combinatorics.Enumerative.Composition
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n : Nat} (_h : 0<n), (1:Nat)=1 := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 ( x1 )
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
