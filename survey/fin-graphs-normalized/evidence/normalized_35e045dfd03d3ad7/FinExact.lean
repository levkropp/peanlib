import GraphSupport
import Arithmetic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n : Nat} (i : Fin n), i.castSucc=i.castSucc := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ( x1.isLt )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
