import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_385e51d19b12 : type_of% @Fin.val_natCast := by
  intro a n inst
  have certificate := Replay.arithmetic (a%n)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_385e51d19b12
