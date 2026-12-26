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
import ListDropRightExact
import ListDropRightExtra
import ListMap2Exact
import Mathlib.Data.List.DropRight
import Mathlib.Data.List.Map2
import Mathlib.Data.Multiset.NatAntidiagonal
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2375b6c16ebb : type_of% @List.rtake_concat_succ := by
  intro α l n x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExtra.rtakeConcat certificate l n x

theorem exact_0c1789dc0cf7 : type_of% @List.rdrop_eq_reverse_drop_reverse := by
  intro α l n
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExtra.rdReverse certificate l n

theorem exact_6a3532ab5907 : type_of% @List.rtake_eq_reverse_take_reverse := by
  intro α l n
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExtra.rtReverse certificate l n

theorem exact_5ab50b788b60 : type_of% @List.map₂Left_eq_zipWith := by
  intro α β γ f as bs h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMap2Exact.left certificate f as bs h

theorem exact_ff8b2f01db9f : type_of% @List.map₂Right_eq_zipWith := by
  intro α β γ f as bs h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListMap2Exact.right certificate f as bs h

theorem exact_ccf8191e82df : ∀ n:Nat,(List.Nat.antidiagonal n).length=n+1 := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExtra.antiCard certificate n

theorem exact_cf35886de920 : ∀ {n:Nat} {x:Nat×Nat}, x∈List.Nat.antidiagonal n ↔ x.1+x.2=n := by
  intro n x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExtra.antiMember certificate

theorem exact_586665b10116 : ∀ n:Nat,(List.Nat.antidiagonal n).Nodup := by
  intro n
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExtra.antiNodup certificate n

theorem exact_8b5dc3589eaf : type_of% @List.rdrop_zero := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropZero certificate l

theorem exact_144af3257553 : type_of% @List.rtake_zero := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rtakeZero certificate l

theorem exact_ff7db82ed0bb : type_of% @List.rdrop_append_length := by
  intro α l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropAppend certificate l r

theorem exact_0af51b425eaa : type_of% @List.rdrop_append_of_le_length := by
  intro α l r k hk
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropAppendLe certificate l r k hk

theorem exact_e6233e61fb2b : type_of% @List.rdrop_add := by
  intro α l i j
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropAdd certificate l i j

theorem exact_a2408dd828c6 : type_of% @List.rdrop_append_length_add := by
  intro α l r k
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropAppendAdd certificate l r k

theorem exact_26a9f266cf87 : type_of% @List.rdrop_concat_succ := by
  intro α l n x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropConcat certificate l n x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2375b6c16ebb
#print axioms Peanlib.FinFunctionExact.exact_0c1789dc0cf7
#print axioms Peanlib.FinFunctionExact.exact_6a3532ab5907
#print axioms Peanlib.FinFunctionExact.exact_5ab50b788b60
#print axioms Peanlib.FinFunctionExact.exact_ff8b2f01db9f
#print axioms Peanlib.FinFunctionExact.exact_ccf8191e82df
#print axioms Peanlib.FinFunctionExact.exact_cf35886de920
#print axioms Peanlib.FinFunctionExact.exact_586665b10116
#print axioms Peanlib.FinFunctionExact.exact_8b5dc3589eaf
#print axioms Peanlib.FinFunctionExact.exact_144af3257553
#print axioms Peanlib.FinFunctionExact.exact_ff7db82ed0bb
#print axioms Peanlib.FinFunctionExact.exact_0af51b425eaa
#print axioms Peanlib.FinFunctionExact.exact_e6233e61fb2b
#print axioms Peanlib.FinFunctionExact.exact_a2408dd828c6
#print axioms Peanlib.FinFunctionExact.exact_26a9f266cf87
