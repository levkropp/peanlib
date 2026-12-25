import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_06304962c8f7 : type_of% @Fin.castPred_castSucc := by
  intro n i h
  have certificate := Replay.arithmetic i.val
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_06304962c8f7
