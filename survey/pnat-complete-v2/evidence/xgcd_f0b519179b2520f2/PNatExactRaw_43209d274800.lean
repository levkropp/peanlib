import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_43209d274800 : type_of% @PNat.XgcdType.flip_b := by
  intro u
  have certificate := Replay.arithmetic u.ap
  exact Subtype.eq certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_43209d274800
