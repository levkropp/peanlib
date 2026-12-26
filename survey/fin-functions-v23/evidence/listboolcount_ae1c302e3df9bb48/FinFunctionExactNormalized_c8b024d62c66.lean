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
theorem exact_c8b024d62c66 : ∀ {α:Type u} (p:α→Prop) [DecidablePred p] (s:Multiset α), Peanlib.MultisetCountClean.countCF p s≤Peanlib.MultisetCountClean.cardCF s := by
  intro α p inst s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetCountClean.bound certificate p s
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c8b024d62c66
