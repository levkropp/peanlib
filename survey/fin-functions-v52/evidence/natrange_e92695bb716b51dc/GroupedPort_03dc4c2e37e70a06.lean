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
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e4f88e4048c1 : ∀ {α:Type u} (n:Nat) (a:α),(List.replicate n a).length=n := by
  intro α n a
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.card certificate n a

theorem exact_dcf6b3d14c5c : ∀ {α:Type u} {a b:α} {n:Nat},b∈List.replicate n a↔n≠0∧b=a := by
  intro α a b n
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.mem certificate a b n

theorem exact_39a8e6420ed7 : ∀ {α:Type u} {a b:α} {n:Nat},b∈List.replicate n a→b=a := by
  intro α a b n h
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.eqMem certificate a b n h

theorem exact_93de30e51abc : ∀ {α:Type u} (n:Nat) (a:α),∀ ⦃b:α⦄,b∈List.replicate n a→b∈[a] := by
  intro α n a
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.singletonSubset certificate n a

theorem exact_5f8f1c13275a : ∀ {α:Type u} {a:α} {n:Nat} {l:List α},(List.replicate n a).Subperm l↔List.Sublist (List.replicate n a) l := by
  intro α a n l
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.repLeCoe certificate a n l

theorem exact_48a28263fbe0 : ∀ {α:Type u} (a:α) {k n:Nat},(List.replicate k a).Subperm (List.replicate n a)↔k≤n := by
  intro α a k n
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.repLeRep certificate a k n

theorem exact_cc4ff94ab739 : ∀ {α:Type u} (a:α) {k n:Nat},k≤n→(List.replicate k a).Subperm (List.replicate n a) := by
  intro α a k n h
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.repMono certificate a k n h

theorem exact_9dd915f28616 : ∀ {α:Type u} [DecidableEq α] (a:α) (n:Nat),(List.replicate n a).countP (fun x=>decide (a=x))=n := by
  intro α inst a n
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.countSelf certificate a n

theorem exact_ca5575379bf5 : ∀ {α:Type u} [DecidableEq α] (a b:α) (n:Nat),(List.replicate n b).countP (fun x=>decide (a=x))=if b=a then n else 0 := by
  intro α inst a b n
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.countRep certificate a b n

theorem exact_e8809f56cb43 : type_of% @List.replicate_subset_singleton := by
  intro α n a
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.singletonSubset certificate n a

theorem exact_4c14f1508c9f : type_of% @List.eq_replicate_length := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.eqLength certificate a l

theorem exact_b16a9c64be42 : type_of% @List.subset_singleton_iff := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.subsetOne certificate a l

theorem exact_24898d3c118c : type_of% @List.replicate_right_injective := by
  intro α n hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.rightInj certificate n hn

theorem exact_b7896bc5f8f2 : type_of% @List.replicate_right_inj := by
  intro α a b n hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.rightIff certificate a b n hn

theorem exact_5c2be8881037 : type_of% @List.replicate_right_inj' := by
  intro α a b n
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.rightIffZero certificate a b n

theorem exact_ce3420517494 : type_of% @List.replicate_left_injective := by
  intro α a
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.leftInj certificate a

theorem exact_c14ee4100923 : type_of% @List.replicate_left_inj := by
  intro α a n m
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.leftIff certificate a n m

theorem exact_7debf24eb108 : type_of% @List.replicate_add := by
  intro α m n a
  have certificate := Replay.exportedNegative
  exact Peanlib.ReplicateExact.add certificate m n a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e4f88e4048c1
#print axioms Peanlib.FinFunctionExact.exact_dcf6b3d14c5c
#print axioms Peanlib.FinFunctionExact.exact_39a8e6420ed7
#print axioms Peanlib.FinFunctionExact.exact_93de30e51abc
#print axioms Peanlib.FinFunctionExact.exact_5f8f1c13275a
#print axioms Peanlib.FinFunctionExact.exact_48a28263fbe0
#print axioms Peanlib.FinFunctionExact.exact_cc4ff94ab739
#print axioms Peanlib.FinFunctionExact.exact_9dd915f28616
#print axioms Peanlib.FinFunctionExact.exact_ca5575379bf5
#print axioms Peanlib.FinFunctionExact.exact_e8809f56cb43
#print axioms Peanlib.FinFunctionExact.exact_4c14f1508c9f
#print axioms Peanlib.FinFunctionExact.exact_b16a9c64be42
#print axioms Peanlib.FinFunctionExact.exact_24898d3c118c
#print axioms Peanlib.FinFunctionExact.exact_b7896bc5f8f2
#print axioms Peanlib.FinFunctionExact.exact_5c2be8881037
#print axioms Peanlib.FinFunctionExact.exact_ce3420517494
#print axioms Peanlib.FinFunctionExact.exact_c14ee4100923
#print axioms Peanlib.FinFunctionExact.exact_7debf24eb108
