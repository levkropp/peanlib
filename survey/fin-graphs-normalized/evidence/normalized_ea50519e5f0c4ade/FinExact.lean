import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n m : Nat} (_h:m=n) (k:Fin n), k.val=k.val := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1 x3.val ( x2 ) ( x3.isLt )
  exact ( certificate )
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
