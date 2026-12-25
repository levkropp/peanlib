import Replay
import FinTableSupport
import Mathlib.Data.Fin.Pigeonhole
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_600f090f2a1a : type_of% @Fin.le_of_embedding := by
  intro m n f
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTable.leOfEmbedding certificate f
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_600f090f2a1a
