import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import Mathlib.Data.Nat.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ee657b398bac : type_of% @Nat.count_iff_forall_not := by
  intro p inst n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountExtra.empty certificate p n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_ee657b398bac
