import Arithmetic
import Mathlib.Data.Ordmap.Invariants
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Ordnode.delta_lt_false := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1 ( x2 ) ( x3 )
  exact ( certificate )

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
