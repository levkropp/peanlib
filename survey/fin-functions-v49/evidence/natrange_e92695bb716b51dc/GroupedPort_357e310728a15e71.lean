import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Multiset.Range
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e5d951c6d058 : ∀ n:Nat,(List.range n).length=n := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.card certificate n

theorem exact_f4f71dd23ed6 : ∀ n:Nat,n∉List.range n := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.notSelf certificate n

theorem exact_6475d7fa9dac : ∀ n:Nat,n∈List.range (n+1) := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.selfSucc certificate n

theorem exact_984f28f1bf76 : ∀ n:Nat,(List.range n).length=n := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.card certificate n

theorem exact_c6632ceb4691 : ∀ n:Nat,n∉List.range n := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.notSelf certificate n

theorem exact_138aef50227b : ∀ n:Nat,n∈List.range (n+1) := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.selfSucc certificate n

theorem exact_537bfb32e443 : ∀ {n m:Nat},m∈List.range n↔m<n := by
  intro n m
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.mem certificate n m

theorem exact_50ff4287a367 : ∀ {m n:Nat},m∈List.range n↔m<n := by
  intro m n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.mem certificate n m

theorem exact_71ab3b631f3f : ∀ {n m:Nat},(∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m)↔n≤m := by
  intro n m
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.subset certificate n m

theorem exact_251c011bfb54 : ∀ {m n:Nat},(∀ ⦃x:Nat⦄,x∈List.range m→x∈List.range n)↔m≤n := by
  intro m n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.subset certificate m n

theorem exact_7b65994d9291 : ∀ ⦃n m:Nat⦄,n≤m→(∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m) := by
  intro n m h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.subsetForward certificate n m h

theorem exact_a8a61f0a68bd : ∀ ⦃n m:Nat⦄,n<m→(∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m)∧¬(∀ ⦃x:Nat⦄,x∈List.range m→x∈List.range n) := by
  intro n m h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.strictSubset certificate n m h

theorem exact_4386e48f33ab : ∀ {a b:Nat},a∈List.range b.succ↔a≤b := by
  intro a b
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.memSucc certificate a b

theorem exact_64458c16b0c6 : ∀ {n x:Nat},x∈List.range n→x≤n := by
  intro n x h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.memLe certificate n x h

theorem exact_92bc4235407b : ∀ {n x:Nat},x∈List.range n→n-x≠0 := by
  intro n x h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.subNeZero certificate n x h

theorem exact_b186a3dc24bc : ∀ {n:Nat},(∃ x,x∈List.range n)↔n≠0 := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.nonempty certificate n

theorem exact_ad06a7cd9425 : ∀ {n:Nat},∃ x,x∈List.range (n+1) := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.nonemptySucc certificate n

theorem exact_3e766a30a9db : ∀ {n:Nat},1<n→∃ x,x∈List.range n∧∃ y,y∈List.range n∧x≠y := by
  intro n h
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.nontrivial certificate n h

theorem exact_10c865d5d3a2 : ∀ n:Nat,(List.range n).Nodup := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeExact.nodup certificate n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_e5d951c6d058
#print axioms Peanlib.FinFunctionExact.exact_f4f71dd23ed6
#print axioms Peanlib.FinFunctionExact.exact_6475d7fa9dac
#print axioms Peanlib.FinFunctionExact.exact_984f28f1bf76
#print axioms Peanlib.FinFunctionExact.exact_c6632ceb4691
#print axioms Peanlib.FinFunctionExact.exact_138aef50227b
#print axioms Peanlib.FinFunctionExact.exact_537bfb32e443
#print axioms Peanlib.FinFunctionExact.exact_50ff4287a367
#print axioms Peanlib.FinFunctionExact.exact_71ab3b631f3f
#print axioms Peanlib.FinFunctionExact.exact_251c011bfb54
#print axioms Peanlib.FinFunctionExact.exact_7b65994d9291
#print axioms Peanlib.FinFunctionExact.exact_a8a61f0a68bd
#print axioms Peanlib.FinFunctionExact.exact_4386e48f33ab
#print axioms Peanlib.FinFunctionExact.exact_64458c16b0c6
#print axioms Peanlib.FinFunctionExact.exact_92bc4235407b
#print axioms Peanlib.FinFunctionExact.exact_b186a3dc24bc
#print axioms Peanlib.FinFunctionExact.exact_ad06a7cd9425
#print axioms Peanlib.FinFunctionExact.exact_3e766a30a9db
#print axioms Peanlib.FinFunctionExact.exact_10c865d5d3a2
