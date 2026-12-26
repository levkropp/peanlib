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
import ReplicateRelations
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e5e0e6e82951 : type_of% @List.pairwise_replicate_of_refl := by
  intro α R a n inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateRelations.pairwiseRefl certificate R a n

theorem exact_65c87c4667f3 : type_of% @List.isChain_replicate_of_rel := by
  intro α r n a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateRelations.chainRep certificate r n a h

theorem exact_f86f26065355 : type_of% @List.isChain_eq_iff_eq_replicate := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateRelations.chainEq certificate l

theorem exact_2831bbea5991 : type_of% @List.isChain_cons_eq_iff_eq_replicate := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateRelations.chainCons certificate a l

theorem exact_e813adb75287 : ∀ {α:Type u} [Preorder α] {a:α} (n:Nat),∀ ⦃i j:Fin (List.replicate n a).length⦄,i.val≤j.val→(List.replicate n a).get i≤(List.replicate n a).get j := by
  intro α inst a n
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateRelations.sortedRep certificate a n

theorem exact_dc31aaf68359 : ∀ {α:Type u} (n:Nat) (a:α), (List.replicate (n+1) a).getLast (fun e=>nomatch e)=a := by
  intro α n a
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateRelations.lastRep certificate n a (fun e=>nomatch e)
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e5e0e6e82951
#print axioms Peanlib.FinFunctionExact.exact_65c87c4667f3
#print axioms Peanlib.FinFunctionExact.exact_f86f26065355
#print axioms Peanlib.FinFunctionExact.exact_2831bbea5991
#print axioms Peanlib.FinFunctionExact.exact_e813adb75287
#print axioms Peanlib.FinFunctionExact.exact_dc31aaf68359
