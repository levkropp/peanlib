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
theorem exact_dfe084d45eb9 : type_of% @Nat.count_succ_eq_succ_count_iff := by
  intro p inst n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountPA.succEqIff certificate p n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_dfe084d45eb9
