import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.succ_ne_last_of_lt := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt ) ( x3 )
  exact (fun h0 => ( certificate ) (congrArg Fin.val ( h0 )))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
