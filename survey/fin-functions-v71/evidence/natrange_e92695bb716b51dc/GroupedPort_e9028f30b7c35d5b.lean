import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import NatRangeSubperm
import ReplicateExact
import RevzipExact
import TakeBoundaryExact
import ListLengthExact
import LastBoundaryExact
import InitsTailsExact
import InitsTailsRelations
import PrefixExact
import SliceSublistExact
import ChainSliceExact
import ChainReverseExact
import Mathlib.Data.List.Chain
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_614382431833 : type_of% @List.isChain_iff_forall_rel_of_append_cons_cons := by
  intro α R l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainReverseExact.adjacentIff certificate R l

theorem exact_6dbc9d90d9fe : type_of% @List.isChain_isInfix := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainReverseExact.adjacentInfix certificate l

theorem exact_1e89fc7c3b89 : type_of% @List.isChain_reverse := by
  intro α R l
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainReverseExact.reverseIff certificate R l

theorem exact_1dfa9912844b : type_of% @List.IsChain.append_overlap := by
  intro α R l m r h1 h2 hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainReverseExact.appendOverlap certificate R l m r h1 h2 hn

theorem exact_4b0138504cc8 : ∀ {α:Type u} {f:α→α} {l:List α},l.IsChain (fun x y=>f x=y)→∀ (i:Nat) (hi:i<l.length),Nat.iterate f i (l.get ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le i) hi⟩)=l.get ⟨i,hi⟩ := by
  intro α f l h i hi
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainReverseExact.iterateIndex certificate f l h i hi

theorem exact_b58052c16995 : type_of% @List.isChain_flatten := by
  intro α R L hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ChainReverseExact.flattenChain certificate R L hn
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_614382431833
#print axioms Peanlib.FinFunctionExact.exact_6dbc9d90d9fe
#print axioms Peanlib.FinFunctionExact.exact_1e89fc7c3b89
#print axioms Peanlib.FinFunctionExact.exact_1dfa9912844b
#print axioms Peanlib.FinFunctionExact.exact_4b0138504cc8
#print axioms Peanlib.FinFunctionExact.exact_b58052c16995
