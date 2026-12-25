import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.le_of_castSucc_lt_of_succ_lt := by
  intro x0 x1 x2 x3 x4 x5
  exact Replay.arithmetic x0 x1.val x2.val x3.val x1.isLt x2.isLt x3.isLt x4 x5

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_0
