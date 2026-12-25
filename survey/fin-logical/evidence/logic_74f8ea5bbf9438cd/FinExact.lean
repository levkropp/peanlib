import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.ne_last_of_ne_last_of_le := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt ) (fun h0 => ( x3 ) (Fin.eq_of_val_eq ( h0 ))) ( x4 )
  exact (fun h0 => ( certificate ) (congrArg Fin.val ( h0 )))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
