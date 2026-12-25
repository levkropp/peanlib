import Replay
import FinTableSupport
import Mathlib.Data.Fin.Pigeonhole
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_daeca2b38493 : type_of% @Fin.le_of_surjective := by
  intro m n f h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTable.leOfSurjective certificate f h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_daeca2b38493
