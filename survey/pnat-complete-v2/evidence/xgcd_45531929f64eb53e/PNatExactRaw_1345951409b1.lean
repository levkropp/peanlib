import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1345951409b1 : type_of% @PNat.XgcdType.flip_isReduced := by
  intro u
  have certificate := Replay.arithmetic u.ap u.bp
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_1345951409b1
