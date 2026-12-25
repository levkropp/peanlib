import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e4082cb31fbb : type_of% @Fin.val_rev_zero := by
  intro n inst
  have certificate := Replay.arithmetic n.pred
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_e4082cb31fbb
