import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_bd62f614c0b9 : type_of% @PNat.XgcdType.flip_v := by
  intro u
  have certificate := Replay.arithmetic u.wp u.x u.y u.zp u.ap u.bp
  exact Prod.ext certificate.1 certificate.2
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_bd62f614c0b9
