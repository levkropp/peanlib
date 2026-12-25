import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_ade1d825d3f0 : type_of% @Fin.castLT_eq_castPred := by
  intro n i h h2
  have certificate := Replay.arithmetic i.val
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_ade1d825d3f0
