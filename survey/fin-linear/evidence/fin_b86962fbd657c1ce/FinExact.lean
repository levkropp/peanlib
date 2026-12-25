import Arithmetic
import Mathlib.Data.Nat.BinaryRec
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Nat.bit_false_apply := by
  intro x0
  exact Replay.arithmetic x0

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_0
