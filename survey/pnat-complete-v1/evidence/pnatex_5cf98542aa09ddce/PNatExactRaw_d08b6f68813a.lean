import GraphSupport
import Arithmetic
import Mathlib.Data.PNat.Defs
namespace Peanlib.PNatStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_d08b6f68813a : type_of% @PNat.mk_lt_mk := by
  intro m n hm hn
  have certificate := Replay.arithmetic m n
  exact certificate
end Peanlib.PNatStructural
#print axioms Peanlib.PNatStructural.exact_d08b6f68813a
