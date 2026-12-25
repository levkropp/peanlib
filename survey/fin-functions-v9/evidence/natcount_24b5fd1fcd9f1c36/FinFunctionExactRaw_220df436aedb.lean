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
theorem exact_220df436aedb : type_of% @Nat.count_lt_count_succ_iff := by
  intro p inst n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountPA.ltSuccIff certificate p n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_220df436aedb
