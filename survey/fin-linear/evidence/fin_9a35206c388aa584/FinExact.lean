import Arithmetic
import Mathlib.Data.PNat.Defs
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @PNat.mk_coe := by
  intro x0 x1
  exact Replay.arithmetic x0 x1

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_0
