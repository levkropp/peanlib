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
import ListOffDiagIndex
import ListZipQuantifiers
import Mathlib.Data.List.Enum
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_70f16fed543d : ∀ {α:Type u} {l:List α} {n:Nat} {p:α×Nat→Prop}, (∀ x∈l.zipIdx n,p x)↔∀ (i:Nat) (h:i<l.length),p (l.get ⟨i,h⟩,n+i) := by
  intro α l n p
  have certificate := Replay.exportedNegative
  exact Peanlib.ListZipQuantifiers.allZip certificate l n p

theorem exact_3f93ad2cddc0 : ∀ {α:Type u} {l:List α} {p:α×Nat→Prop}, (∀ x∈l.zipIdx,p x)↔∀ (i:Nat) (h:i<l.length),p (l.get ⟨i,h⟩,i) := by
  intro α l p
  have certificate := Replay.exportedNegative
  exact Peanlib.ListZipQuantifiers.allZipZero certificate l p

theorem exact_33935031e5ee : ∀ {α:Type u} {l:List α} {n:Nat} {p:α×Nat→Prop}, (∃ x∈l.zipIdx n,p x)↔∃ (i:Nat) (h:i<l.length),p (l.get ⟨i,h⟩,n+i) := by
  intro α l n p
  have certificate := Replay.exportedNegative
  exact Peanlib.ListZipQuantifiers.existsZip certificate l n p

theorem exact_5186490fdbb2 : ∀ {α:Type u} {l:List α} {p:α×Nat→Prop}, (∃ x∈l.zipIdx,p x)↔∃ (i:Nat) (h:i<l.length),p (l.get ⟨i,h⟩,i) := by
  intro α l p
  have certificate := Replay.exportedNegative
  exact Peanlib.ListZipQuantifiers.existsZipZero certificate l p
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_70f16fed543d
#print axioms Peanlib.FinFunctionExact.exact_3f93ad2cddc0
#print axioms Peanlib.FinFunctionExact.exact_33935031e5ee
#print axioms Peanlib.FinFunctionExact.exact_5186490fdbb2
