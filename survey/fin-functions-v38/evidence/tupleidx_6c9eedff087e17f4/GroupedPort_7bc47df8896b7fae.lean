import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import FinTupleIndex
import ListNodupCount
import ListPermAuxIndex
import Mathlib.Data.List.Permutation
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8bf2e6469a11 : type_of% @List.get_permutations'Aux := by
  intro α s x n hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermAuxIndex.auxGet certificate s x n hn

theorem exact_1da6a0e2d8a8 : ∀ {α:Type u} (s:List α) (x:α) (n:Nat) (hn:n<(List.permutations'Aux x s).length), (List.permutations'Aux x s).get ⟨n,hn⟩=s.insertIdx n x := by
  intro α s x n hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermAuxIndex.auxGet certificate s x n hn

theorem exact_100775cded82 : type_of% @List.injective_permutations'Aux := by
  intro α x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermAuxIndex.auxInjective certificate x

theorem exact_218f2901af89 : type_of% @List.nodup_permutations'Aux_iff := by
  intro α l x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermAuxIndex.auxNodupIff certificate l x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8bf2e6469a11
#print axioms Peanlib.FinFunctionExact.exact_1da6a0e2d8a8
#print axioms Peanlib.FinFunctionExact.exact_100775cded82
#print axioms Peanlib.FinFunctionExact.exact_218f2901af89
