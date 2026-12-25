import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_f2bdb23ea4b1 : type_of% @Fin.castPred_mk := by
  intro n i h1 h2 h3
  have certificate := Replay.arithmetic i
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_f2bdb23ea4b1
