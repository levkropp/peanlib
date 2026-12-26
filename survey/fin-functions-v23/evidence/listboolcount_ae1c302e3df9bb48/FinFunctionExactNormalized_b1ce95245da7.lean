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
theorem exact_b1ce95245da7 : ∀ {α:Type u} [DecidableEq α] (a:α) (s:Multiset α), Peanlib.MultisetCountClean.countCF (a=·) s≤Peanlib.MultisetCountClean.cardCF s := by
  intro α inst a s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetCountClean.elemBound certificate a s
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b1ce95245da7
