import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.castLE_castSucc := by
  intro x0 x1 x2 x3
  apply Fin.eq_of_val_eq
  exact Replay.arithmetic x0 x1 x2.val x2.isLt x3

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_0
