import Replay
import FinTableSupport
import Mathlib.Data.Fin.Pigeonhole
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a0980ee8e5e9 : type_of% @Fin.lt_of_injective_of_notMem := by
  intro m n f h b hb
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTable.ltOfInjectiveMissing certificate f h b hb
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a0980ee8e5e9
