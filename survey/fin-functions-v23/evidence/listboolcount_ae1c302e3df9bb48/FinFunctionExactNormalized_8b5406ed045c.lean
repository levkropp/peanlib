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
theorem exact_8b5406ed045c : ∀ {α:Type u} (p:α→Prop) [DecidablePred p] (s:Multiset α), Peanlib.MultisetCountClean.cardCF s=Peanlib.MultisetCountClean.countCF p s+Peanlib.MultisetCountClean.countCF (fun x=>¬p x) s := by
  intro α p inst s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetCountClean.partitionCF certificate p s
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8b5406ed045c
