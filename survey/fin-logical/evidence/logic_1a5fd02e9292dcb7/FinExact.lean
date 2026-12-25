import Arithmetic
import Mathlib.Data.Ordmap.Invariants
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Ordnode.not_le_delta := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 ( x1 )
  exact (Nat.not_le_of_lt ( certificate ))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
