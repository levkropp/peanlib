import Replay
import FinTableSupport
import Mathlib.Data.Fin.Pigeonhole
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_cbeba1fe374a : type_of% @Fin.le_of_injective := by
  intro m n f h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTable.leOfInjective certificate f h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_cbeba1fe374a
