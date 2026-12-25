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
theorem exact_2e581aeba37e : type_of% @Nat.count_strict_mono := by
  intro p inst m n hm hmn
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountPA.strictMono certificate p m n hm hmn
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2e581aeba37e
