import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5e4baf74d8df : type_of% @PNat.XgcdType.flip_y := by
  intro u
  have certificate := Replay.arithmetic u.x
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_5e4baf74d8df
