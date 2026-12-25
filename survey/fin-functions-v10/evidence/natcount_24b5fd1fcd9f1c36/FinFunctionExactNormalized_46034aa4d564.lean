import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountCard
import Mathlib.Data.Nat.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_46034aa4d564 : ∀ (p:Nat→Prop) [DecidablePred p] (n:Nat), Nat.count p n=(Peanlib.NatCountCard.filteredSubtype p n).length := by
  intro p inst n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatCountCard.countSubtype certificate p n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_46034aa4d564
