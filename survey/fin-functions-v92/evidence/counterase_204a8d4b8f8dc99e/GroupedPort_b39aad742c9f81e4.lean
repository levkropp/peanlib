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
import Mathlib.Data.List.Lattice
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c2c8d7040dd1 : type_of% @List.mem_union_left := by
  intro α l a inst h r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.memUnionLeft certificate a l r h

theorem exact_c0009a6d8c70 : type_of% @List.mem_union_right := by
  intro α r a inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.memUnionRight certificate a l r h

theorem exact_d2547b601578 : type_of% @List.sublist_suffix_of_union := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.unionShape certificate l r

theorem exact_cce01e5c5763 : type_of% @List.suffix_union_right := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.unionSuffix certificate l r

theorem exact_d16baacd5475 : type_of% @List.union_sublist_append := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.unionSublist certificate l r

theorem exact_d9a8531593fd : type_of% @List.forall_mem_union := by
  intro α l r p inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.forallUnion certificate p l r

theorem exact_015ae566e651 : type_of% @List.forall_mem_of_forall_mem_union_left := by
  intro α l r p inst h
  have certificate := Replay.exportedNegative
  exact ((Peanlib.ListUnionInterExact.forallUnion certificate p l r).mp h).1

theorem exact_70058580b400 : type_of% @List.forall_mem_of_forall_mem_union_right := by
  intro α l r p inst h
  have certificate := Replay.exportedNegative
  exact ((Peanlib.ListUnionInterExact.forallUnion certificate p l r).mp h).2

theorem exact_19087d724af8 : type_of% @List.Subset.union_eq_right := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.subsetUnion certificate l r (fun x hx=>h hx)

theorem exact_0f2c6bd061ab : type_of% @List.inter_cons_of_mem := by
  intro α r a inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.interConsMem certificate a l r h

theorem exact_404be0ca83a1 : type_of% @List.inter_cons_of_notMem := by
  intro α r a inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.interConsNot certificate a l r h

theorem exact_c0d1148aec0a : ∀ {α:Type u} {r:List α} {a:α} [DecidableEq α] (l:List α), (a::l).inter r=@ite (List α) (a∈r) (Peanlib.ListDedupCount.decMemCF a r) (a::l.inter r) (l.inter r) := by
  intro α r a inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.interConsIf certificate a l r

theorem exact_26f75c7db6a3 : type_of% @List.inter_nil' := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.interNilRight certificate l

theorem exact_7526604f4efd : type_of% @List.mem_of_mem_inter_left := by
  intro α l r a inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.interSubsetL certificate a l r h

theorem exact_22e707535a65 : type_of% @List.mem_of_mem_inter_right := by
  intro α l r a inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.interSubsetR certificate a l r h

theorem exact_ba8ccf748b2e : type_of% @List.mem_inter_of_mem_of_mem := by
  intro α l r a inst hl hr
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.interBoth certificate a l r hl hr

theorem exact_0a68f705591e : type_of% @List.inter_subset_left := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact fun {a} h=>Peanlib.ListUnionInterExact.interSubsetL certificate a l r h

theorem exact_c8741f57295b : type_of% @List.inter_subset_right := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact fun {a} h=>Peanlib.ListUnionInterExact.interSubsetR certificate a l r h

theorem exact_4a0c1456ed6d : type_of% @List.subset_inter := by
  intro α inst l r s hl hr
  have certificate := Replay.exportedNegative
  exact fun {a} h=>Peanlib.ListUnionInterExact.interBoth certificate a r s (hl h) (hr h)

theorem exact_6d4e56b75df8 : type_of% @List.inter_eq_nil_iff_disjoint := by
  intro α l r inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.interDisjoint certificate l r

theorem exact_b99c16c9bab3 : type_of% @List.Disjoint.inter_eq_nil := by
  intro α l r inst h
  have certificate := Replay.exportedNegative
  exact (Peanlib.ListUnionInterExact.interDisjoint certificate l r).mpr h

theorem exact_e15ccf96849d : type_of% @List.forall_mem_inter_of_forall_left := by
  intro α l p inst h r a ha
  have certificate := Replay.exportedNegative
  exact h a (Peanlib.ListUnionInterExact.interSubsetL certificate a l r ha)

theorem exact_bf10b47e3c1d : type_of% @List.forall_mem_inter_of_forall_right := by
  intro α r p inst l h a ha
  have certificate := Replay.exportedNegative
  exact h a (Peanlib.ListUnionInterExact.interSubsetR certificate a l r ha)

theorem exact_7082247a97f6 : type_of% @List.Subset.inter_eq_left := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.subsetInter certificate l r (fun x hx=>h hx)

theorem exact_7b8ce6184acb : type_of% @List.Sublist.inter_left := by
  intro α inst l r s h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.sublistInterL certificate l h

theorem exact_5d1ac9dfa29e : type_of% @List.Sublist.inter_right := by
  intro α inst l r s h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.sublistInterR certificate s h

theorem exact_60f2f2116110 : ∀ {α:Type u} {r:List α} {a:α} [DecidableEq α] (l:List α), a∈r → Peanlib.ListBagClean.bagCF (a::l) r=a::Peanlib.ListBagClean.bagCF l (r.erase a) := by
  intro α r a inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.consMem certificate a l r h

theorem exact_988a876cdeeb : ∀ {α:Type u} {r:List α} {a:α} [DecidableEq α] (l:List α), a∈r → Peanlib.ListBagClean.bagCF (a::l) r=a::Peanlib.ListBagClean.bagCF l (r.erase a) := by
  intro α r a inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.consMem certificate a l r h

theorem exact_8a8d19a9d152 : ∀ {α:Type u} {r:List α} {a:α} [DecidableEq α] (l:List α), a∉r → Peanlib.ListBagClean.bagCF (a::l) r=Peanlib.ListBagClean.bagCF l r := by
  intro α r a inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.consNotMem certificate a l r h

theorem exact_7c5c1dce3dec : ∀ {α:Type u} {r:List α} {a:α} [DecidableEq α] (l:List α), a∉r → Peanlib.ListBagClean.bagCF (a::l) r=Peanlib.ListBagClean.bagCF l r := by
  intro α r a inst l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.consNotMem certificate a l r h

theorem exact_485402efdcc3 : ∀ {α:Type u} {l r:List α} {a:α} [DecidableEq α], Peanlib.ListBagClean.bagCF (a::l) r=@ite (List α) (a∈r) (Peanlib.ListDedupCount.decMemCF a r) (a::Peanlib.ListBagClean.bagCF l (r.erase a)) (Peanlib.ListBagClean.bagCF l r) := by
  intro α l r a inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.consIf certificate a l r

theorem exact_74a0203ac85a : ∀ {α:Type u} {l r:List α} {a:α} [DecidableEq α], Peanlib.ListBagClean.bagCF (a::l) r=@ite (List α) (a∈r) (Peanlib.ListDedupCount.decMemCF a r) (a::Peanlib.ListBagClean.bagCF l (r.erase a)) (Peanlib.ListBagClean.bagCF l r) := by
  intro α l r a inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.consIf certificate a l r

theorem exact_ebcdc92aa410 : ∀ {α:Type u} [DecidableEq α] {a:α} {l r:List α}, a∈Peanlib.ListBagClean.bagCF l r ↔ a∈l∧a∈r := by
  intro α inst a l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.bagMem certificate a l r

theorem exact_0fbf9f4cdd54 : ∀ {α:Type u} [DecidableEq α] {a:α} {l r:List α}, (Peanlib.ListBagClean.bagCF l r).count a=Nat.min (l.count a) (r.count a) := by
  intro α inst a l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.bagCount certificate a l r

theorem exact_1118e7077823 : ∀ {α:Type u} [DecidableEq α] {l r:List α}, (Peanlib.ListBagClean.bagCF l r).Sublist l := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.bagSublist certificate l r

theorem exact_ede5dcd46d47 : ∀ {α:Type u} [DecidableEq α] (l r:List α), Peanlib.ListBagClean.bagCF l r=[]↔l.inter r=[] := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListUnionInterExact.bagInterNilIff certificate l r

theorem exact_5ae5cfb0bd41 : ∀ {α:Type u} {l r:List α} [DecidableEq α], Peanlib.ListBagClean.bagCF l r=[]↔l.Disjoint r := by
  intro α l r inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.bagDisjoint certificate l r

theorem exact_36787b3d6701 : ∀ {α:Type u} {l r:List α} [DecidableEq α], l.Nodup → (Peanlib.ListBagClean.bagCF l r).Nodup := by
  intro α l r inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.nodupLeft certificate l r h

theorem exact_28660ce5ca7a : ∀ {α:Type u} {l r:List α} [DecidableEq α], r.Nodup → (Peanlib.ListBagClean.bagCF l r).Nodup := by
  intro α l r inst h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListBagInterExact.nodupRight certificate l r h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c2c8d7040dd1
#print axioms Peanlib.FinFunctionExact.exact_c0009a6d8c70
#print axioms Peanlib.FinFunctionExact.exact_d2547b601578
#print axioms Peanlib.FinFunctionExact.exact_cce01e5c5763
#print axioms Peanlib.FinFunctionExact.exact_d16baacd5475
#print axioms Peanlib.FinFunctionExact.exact_d9a8531593fd
#print axioms Peanlib.FinFunctionExact.exact_015ae566e651
#print axioms Peanlib.FinFunctionExact.exact_70058580b400
#print axioms Peanlib.FinFunctionExact.exact_19087d724af8
#print axioms Peanlib.FinFunctionExact.exact_0f2c6bd061ab
#print axioms Peanlib.FinFunctionExact.exact_404be0ca83a1
#print axioms Peanlib.FinFunctionExact.exact_c0d1148aec0a
#print axioms Peanlib.FinFunctionExact.exact_26f75c7db6a3
#print axioms Peanlib.FinFunctionExact.exact_7526604f4efd
#print axioms Peanlib.FinFunctionExact.exact_22e707535a65
#print axioms Peanlib.FinFunctionExact.exact_ba8ccf748b2e
#print axioms Peanlib.FinFunctionExact.exact_0a68f705591e
#print axioms Peanlib.FinFunctionExact.exact_c8741f57295b
#print axioms Peanlib.FinFunctionExact.exact_4a0c1456ed6d
#print axioms Peanlib.FinFunctionExact.exact_6d4e56b75df8
#print axioms Peanlib.FinFunctionExact.exact_b99c16c9bab3
#print axioms Peanlib.FinFunctionExact.exact_e15ccf96849d
#print axioms Peanlib.FinFunctionExact.exact_bf10b47e3c1d
#print axioms Peanlib.FinFunctionExact.exact_7082247a97f6
#print axioms Peanlib.FinFunctionExact.exact_7b8ce6184acb
#print axioms Peanlib.FinFunctionExact.exact_5d1ac9dfa29e
#print axioms Peanlib.FinFunctionExact.exact_60f2f2116110
#print axioms Peanlib.FinFunctionExact.exact_988a876cdeeb
#print axioms Peanlib.FinFunctionExact.exact_8a8d19a9d152
#print axioms Peanlib.FinFunctionExact.exact_7c5c1dce3dec
#print axioms Peanlib.FinFunctionExact.exact_485402efdcc3
#print axioms Peanlib.FinFunctionExact.exact_74a0203ac85a
#print axioms Peanlib.FinFunctionExact.exact_ebcdc92aa410
#print axioms Peanlib.FinFunctionExact.exact_0fbf9f4cdd54
#print axioms Peanlib.FinFunctionExact.exact_1118e7077823
#print axioms Peanlib.FinFunctionExact.exact_ede5dcd46d47
#print axioms Peanlib.FinFunctionExact.exact_5ae5cfb0bd41
#print axioms Peanlib.FinFunctionExact.exact_36787b3d6701
#print axioms Peanlib.FinFunctionExact.exact_28660ce5ca7a
