import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.prop := by
  intro x0 x1
  exact Replay.arithmetic x0 x1.val x1.isLt

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_0
