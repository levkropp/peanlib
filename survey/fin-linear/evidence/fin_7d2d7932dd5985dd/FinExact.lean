import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.castSucc_le_succ := by
  intro x0 x1
  exact Replay.arithmetic x0 x1.val x1.isLt

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_0
