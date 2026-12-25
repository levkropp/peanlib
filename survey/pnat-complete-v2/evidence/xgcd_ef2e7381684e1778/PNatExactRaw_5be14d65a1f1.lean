import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5be14d65a1f1 : type_of% @PNat.XgcdType.flip_isSpecial := by
  intro u
  have certificate := Replay.arithmetic u.wp u.x u.y u.zp
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_5be14d65a1f1
