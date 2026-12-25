import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Defs
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1dc37169a3ca : type_of% @PNat.mk_le_mk := by
  intro m n hm hn
  have certificate := Replay.arithmetic m n
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_1dc37169a3ca
