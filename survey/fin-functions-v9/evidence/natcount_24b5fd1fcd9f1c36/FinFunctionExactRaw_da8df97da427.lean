import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import Mathlib.Data.Nat.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_da8df97da427 : type_of% @Nat.count_injective := by
  intro p inst m n hm hn h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountPA.inj certificate p m n hm hn h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_da8df97da427
