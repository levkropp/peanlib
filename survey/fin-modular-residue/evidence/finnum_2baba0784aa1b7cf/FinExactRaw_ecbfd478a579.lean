import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_ecbfd478a579 : type_of% @Fin.val_one' := by
  intro n inst
  have certificate := Replay.arithmetic (1%n)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_ecbfd478a579
