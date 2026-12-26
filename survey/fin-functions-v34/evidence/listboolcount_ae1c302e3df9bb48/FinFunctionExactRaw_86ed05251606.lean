import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListNodupCount
import Mathlib.Data.List.Nodup
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_86ed05251606 : type_of% @List.count_eq_one_of_mem := by
  intro α d law a l h ha
  have certificate := Replay.exportedNegative
  exact Peanlib.ListNodupCount.oneOfMem certificate l a h ha
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_86ed05251606
