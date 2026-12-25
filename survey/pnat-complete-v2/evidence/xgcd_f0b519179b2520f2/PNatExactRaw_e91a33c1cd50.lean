import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e91a33c1cd50 : type_of% @PNat.XgcdType.flip_a := by
  intro u
  have certificate := Replay.arithmetic u.bp
  exact Subtype.eq certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_e91a33c1cd50
