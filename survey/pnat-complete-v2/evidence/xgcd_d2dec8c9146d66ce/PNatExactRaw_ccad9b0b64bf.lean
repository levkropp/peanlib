import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ccad9b0b64bf : type_of% @PNat.XgcdType.step_isSpecial := by
  intro u h
  have certificate := Replay.arithmetic u.wp u.x u.y u.zp u.q h
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_ccad9b0b64bf
