import Replay
import FinTableSupport
import Mathlib.Data.Fin.Embedding
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7e186e47cb6b : type_of% @Fin.nonempty_embedding_iff := by
  intro n m
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTable.nonemptyEmbeddingIff certificate
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7e186e47cb6b
