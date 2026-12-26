import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import ListEraseIndex
import ListNodupCount
import ListDedupCount
import ListCountErase
import ListBagClean
import ListBagInterExact
import ListUnionInterExact
import ListLatticeExtraExact
import Mathlib.Data.List.Lattice
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_30de36ce2e26 : type_of% @List.inter_reverse := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.interRev certificate l r

theorem exact_f7a66f84f70d : type_of% @List.inter_nil := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.interNilLeft certificate l

theorem exact_cb4879a9af92 : ∀ {α:Type u} [DecidableEq α] (l:List α), Peanlib.ListBagClean.bagCF [] l=[] := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.bagNilLeft certificate l

theorem exact_0ec3efbd85fb : ∀ {α:Type u} [DecidableEq α] (l:List α), Peanlib.ListBagClean.bagCF l []=[] := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.bagNilRight certificate l

theorem exact_c9610d144042 : ∀ {α:Type u} {l:List α} {a:α} [DecidableEq α] (r:List α), a∉l → Peanlib.ListBagClean.bagCF l (a::r)=Peanlib.ListBagClean.bagCF l r := by
  intro α l a inst r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.bagConsRightAbsent certificate a l r h

theorem exact_142b49171407 : ∀ {α:Type u} {l r:List α} {a:α} [DecidableEq α], a∉l → Peanlib.ListBagClean.bagCF l (r.erase a)=Peanlib.ListBagClean.bagCF l r := by
  intro α l r a inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.bagEraseRightAbsent certificate a l r h

theorem exact_bdef81995f79 : ∀ {α:Type u} {l r:List α} {a:α} [DecidableEq α], a∉r → Peanlib.ListBagClean.bagCF (l.erase a) r=Peanlib.ListBagClean.bagCF l r := by
  intro α l r a inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.bagEraseLeftAbsent certificate a l r h

theorem exact_7cfc35d6144d : ∀ {α:Type u} {l:List α} [DecidableEq α] (a:α), Peanlib.ListBagClean.bagCF [a] l=@ite (List α) (a∈l) (Peanlib.ListDedupCount.decMemCF a l) [a] [] := by
  intro α l inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.singletonBag certificate a l

theorem exact_e5dd1ced81a8 : ∀ {α:Type u} {l:List α} [DecidableEq α] (a:α), Peanlib.ListBagClean.bagCF l [a]=@ite (List α) (a∈l) (Peanlib.ListDedupCount.decMemCF a l) [a] [] := by
  intro α l inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.bagSingleton certificate a l

theorem exact_0d5333eb72ad : ∀ {α:Type u} {l r:List α} [DecidableEq α], (Peanlib.ListBagClean.bagCF l r).Sublist (l.inter r) := by
  intro α l r inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLatticeExtraExact.bagSublistInter certificate l r
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_30de36ce2e26
#print axioms Peanlib.FinFunctionExact.exact_f7a66f84f70d
#print axioms Peanlib.FinFunctionExact.exact_cb4879a9af92
#print axioms Peanlib.FinFunctionExact.exact_0ec3efbd85fb
#print axioms Peanlib.FinFunctionExact.exact_c9610d144042
#print axioms Peanlib.FinFunctionExact.exact_142b49171407
#print axioms Peanlib.FinFunctionExact.exact_bdef81995f79
#print axioms Peanlib.FinFunctionExact.exact_7cfc35d6144d
#print axioms Peanlib.FinFunctionExact.exact_e5dd1ced81a8
#print axioms Peanlib.FinFunctionExact.exact_0d5333eb72ad
