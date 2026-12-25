import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Xgcd
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_247f7b09df5d : type_of% @PNat.XgcdType.start_isSpecial := by
  intro a b
  have certificate := Replay.arithmetic 
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_247f7b09df5d
