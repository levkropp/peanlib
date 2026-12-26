import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinTupleInsert
import FinTupleCons
import FinTuplePartitions
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_036a4e2a2e5d : ∀ {α:Type u} {n:Nat} {x:Fin n ↪ α} {a:α} {ha:¬∃ i:Fin n,x.toFun i=a} {i:Fin n}, @Fin.snoc n (fun _=>α) x.toFun a i.castSucc=x.toFun i := by
  intro α n x a ha i
  have certificate := Replay.exportedNegative
  exact @Peanlib.FinTupleInsert.snocCastSucc certificate n (fun _=>α) x.toFun a i

theorem exact_80be039457bb : ∀ {α:Type u} {n:Nat} {x:Fin n ↪ α} {a:α} {ha:¬∃ i:Fin n,x.toFun i=a}, @Fin.snoc n (fun _=>α) x.toFun a (Fin.last n)=a := by
  intro α n x a ha
  have certificate := Replay.exportedNegative
  exact @Peanlib.FinTupleInsert.snocLast certificate n (fun _=>α) x.toFun a

theorem exact_357974843778 : type_of% @Fin.eq_castSucc_of_ne_last := by
  intro n x h
  have certificate := Replay.exportedNegative
  exact (Peanlib.FinTuplePartitions.lastPartition certificate x).elim (fun e=>False.elim (h e)) id

theorem exact_54d4f3b780ed : type_of% @Fin.eq_castSucc_or_eq_last := by
  intro n i
  have certificate := Replay.exportedNegative
  exact (Peanlib.FinTuplePartitions.lastPartition certificate i).elim Or.inr (fun h=>let ⟨j,e⟩:=h;Or.inl ⟨j,e.symm⟩)

theorem exact_99a2ebb48b61 : type_of% @Fin.forall_fin_succ' := by
  intro n P
  have certificate := Replay.exportedNegative
  exact (Peanlib.FinTuplePartitions.forallLast certificate P).trans ⟨fun h=>⟨h.2,h.1⟩,fun h=>⟨h.2,h.1⟩⟩

theorem exact_21a239f02da5 : type_of% @Fin.exists_fin_succ' := by
  intro n P
  have certificate := Replay.exportedNegative
  exact (Peanlib.FinTuplePartitions.existsLast certificate P).trans ⟨fun h=>h.elim Or.inr Or.inl,fun h=>h.elim Or.inr Or.inl⟩
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_036a4e2a2e5d
#print axioms Peanlib.FinFunctionExact.exact_80be039457bb
#print axioms Peanlib.FinFunctionExact.exact_357974843778
#print axioms Peanlib.FinFunctionExact.exact_54d4f3b780ed
#print axioms Peanlib.FinFunctionExact.exact_99a2ebb48b61
#print axioms Peanlib.FinFunctionExact.exact_21a239f02da5
