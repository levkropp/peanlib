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
import ListSubpermCount
import ListDedupExact
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Duplicate
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6d0070e77c35 : type_of% @List.dedup_nil := by
  intro α inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.dedupEmpty certificate

theorem exact_eb3c22d3475c : type_of% @List.dedup_cons_of_mem' := by
  intro α inst a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.consMemDedup certificate a l h

theorem exact_8f2abf691b0c : type_of% @List.dedup_cons_of_notMem' := by
  intro α inst a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.consNotDedup certificate a l h

theorem exact_0909063571c1 : type_of% @List.dedup_cons_of_mem := by
  intro α inst a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.consMem certificate a l h

theorem exact_cac67eed4586 : type_of% @List.dedup_cons_of_notMem := by
  intro α inst a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.consNot certificate a l h

theorem exact_984fc7225a6b : type_of% @List.mem_dedup := by
  intro α inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.memPA certificate a l

theorem exact_df6f9e0e478a : ∀ {α:Type u} [DecidableEq α] (a:α) (l:List α), (a::l).dedup=@ite (List α) (a∈l.dedup) (Peanlib.ListDedupCount.decMemCF a l.dedup) l.dedup (a::l.dedup) := by
  intro α inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.consIfDedup certificate a l

theorem exact_d25193ac27dc : ∀ {α:Type u} [DecidableEq α] (a:α) (l:List α), (a::l).dedup=@ite (List α) (a∈l) (Peanlib.ListDedupCount.decMemCF a l) l.dedup (a::l.dedup) := by
  intro α inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.consIf certificate a l

theorem exact_9bfb422aa928 : type_of% @List.dedup_sublist := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.sublist certificate l

theorem exact_8859b6427494 : type_of% @List.dedup_subset := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact fun {a} h=>(Peanlib.ListDedupExact.memPA certificate a l).mp h

theorem exact_c10496fc6d7e : type_of% @List.subset_dedup := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact fun {a} h=>(Peanlib.ListDedupExact.memPA certificate a l).mpr h

theorem exact_8222e3d36c6c : type_of% @List.nodup_dedup := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.nodupPA certificate l

theorem exact_b16a64febb0d : ∀ {α:Type u} [DecidableEq α] [Inhabited α] (l:List α), l.dedup.headI=@ite α (l.headI∈l.tail) (Peanlib.ListDedupCount.decMemCF l.headI l.tail) l.tail.dedup.headI l.headI := by
  intro α inst inh l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.headIFormula certificate l

theorem exact_421d0b981677 : ∀ {α:Type u} [DecidableEq α] [Inhabited α] (l:List α), l.dedup.tail=@ite (List α) (l.headI∈l.tail) (Peanlib.ListDedupCount.decMemCF l.headI l.tail) l.tail.dedup.tail l.tail.dedup := by
  intro α inst inh l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.tailFormula certificate l

theorem exact_c150d9154d7d : type_of% @List.dedup_eq_self := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.selfIff certificate l

theorem exact_476c283ef467 : type_of% @List.dedup_eq_cons := by
  intro α inst l a r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.eqConsIff certificate l a r

theorem exact_1c57d1fc6be6 : type_of% @List.dedup_eq_nil := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.nilIff certificate l

theorem exact_2b5eeefdd406 : type_of% @List.Nodup.dedup := by
  intro α inst l h
  have certificate := Replay.exportedNegative
  exact (Peanlib.ListDedupExact.selfIff certificate l).mpr h

theorem exact_954f4e55a88a : type_of% @List.dedup_idem := by
  intro α inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.idem certificate l

theorem exact_2b990250fca1 : type_of% @List.dedup_append := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.appendEq certificate l r

theorem exact_ae088834417d : type_of% @List.dedup_map_of_injective := by
  intro α β inst inst2 f hf l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.mapInjective certificate f hf l

theorem exact_8191e86ce675 : type_of% @List.Subset.dedup_append_right := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.appendSubset certificate l r h

theorem exact_116a48e7bda3 : type_of% @List.Disjoint.union_eq := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.disjointUnion certificate l r h

theorem exact_d123b25750af : type_of% @List.Disjoint.dedup_append := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.disjointAppend certificate l r h

theorem exact_a717b16d42b8 : type_of% @List.replicate_dedup := by
  intro α inst a n h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.replicateDedup certificate a n h

theorem exact_a5c5e39aa5f2 : type_of% @List.Perm.dedup := by
  intro α inst l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.permDedup certificate h

theorem exact_8db47899cfe8 : type_of% @List.duplicate_iff_two_le_count := by
  intro α l a inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupExact.duplicateCount certificate a l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6d0070e77c35
#print axioms Peanlib.FinFunctionExact.exact_eb3c22d3475c
#print axioms Peanlib.FinFunctionExact.exact_8f2abf691b0c
#print axioms Peanlib.FinFunctionExact.exact_0909063571c1
#print axioms Peanlib.FinFunctionExact.exact_cac67eed4586
#print axioms Peanlib.FinFunctionExact.exact_984fc7225a6b
#print axioms Peanlib.FinFunctionExact.exact_df6f9e0e478a
#print axioms Peanlib.FinFunctionExact.exact_d25193ac27dc
#print axioms Peanlib.FinFunctionExact.exact_9bfb422aa928
#print axioms Peanlib.FinFunctionExact.exact_8859b6427494
#print axioms Peanlib.FinFunctionExact.exact_c10496fc6d7e
#print axioms Peanlib.FinFunctionExact.exact_8222e3d36c6c
#print axioms Peanlib.FinFunctionExact.exact_b16a64febb0d
#print axioms Peanlib.FinFunctionExact.exact_421d0b981677
#print axioms Peanlib.FinFunctionExact.exact_c150d9154d7d
#print axioms Peanlib.FinFunctionExact.exact_476c283ef467
#print axioms Peanlib.FinFunctionExact.exact_1c57d1fc6be6
#print axioms Peanlib.FinFunctionExact.exact_2b5eeefdd406
#print axioms Peanlib.FinFunctionExact.exact_954f4e55a88a
#print axioms Peanlib.FinFunctionExact.exact_2b990250fca1
#print axioms Peanlib.FinFunctionExact.exact_ae088834417d
#print axioms Peanlib.FinFunctionExact.exact_8191e86ce675
#print axioms Peanlib.FinFunctionExact.exact_116a48e7bda3
#print axioms Peanlib.FinFunctionExact.exact_d123b25750af
#print axioms Peanlib.FinFunctionExact.exact_a717b16d42b8
#print axioms Peanlib.FinFunctionExact.exact_a5c5e39aa5f2
#print axioms Peanlib.FinFunctionExact.exact_8db47899cfe8
