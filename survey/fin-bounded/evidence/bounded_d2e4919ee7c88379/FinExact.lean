import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinBounded
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.size_positive' := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 (match ( x1 ) with | ⟨w0⟩ => ⟨w0.val, w0.isLt, rfl⟩)
  exact ( certificate )

end Peanlib.FinBounded
#print axioms Peanlib.FinBounded.exact_0
