import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_27e6a9f73989 : type_of% @PNat.XgcdType.flip_w := by
  intro u
  have certificate := Replay.arithmetic u.zp
  exact Subtype.eq certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_27e6a9f73989
