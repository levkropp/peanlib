import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import MultisetCountClean
import Mathlib.Data.Multiset.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9d90c94e9e96 : ∀ {α:Type u} {s:Multiset α}, Peanlib.MultisetCountClean.countCF (fun _=>False) s=0 := by
  intro α s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetCountClean.countFalse certificate s
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9d90c94e9e96
