import Replay
import FinTableBase
import FinTableSupport
import FinTupleIndex
import FinTupleCons
import FinTupleEtaExact
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_cc17824ed056 : ∀ {α : Fin 0 → Type u} [∀ i, Preorder (α i)] (f g : ∀ i,α i), ∀ i,f i ≤ g i := by
  intro α inst f g
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleEtaExact.tupleZeroLe certificate f g

theorem exact_af75de74cade : ∀ {n : Nat} {α : Fin (n+1) → Sort u}, Function.Injective2 (@Peanlib.FinTupleCons.consCF n α) := by
  intro n α
  have certificate := Replay.exportedNegative
  exact fun x y f g h => Peanlib.FinTupleEtaExact.consInjTwo certificate h

theorem exact_1116ee2323a5 : ∀ {n : Nat} {α : Fin (n+1) → Sort u} {x y : α (Peanlib.FinTupleCons.zeroAt n)} {f g : ∀ i : Fin n, α i.succ}, Peanlib.FinTupleCons.consCF x f = Peanlib.FinTupleCons.consCF y g ↔ x=y ∧ f=g := by
  intro n α x y f g
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleEtaExact.consInjIff certificate

theorem exact_5878eca11340 : ∀ {n : Nat} {α : Fin (n+1) → Sort u} (x : α (Peanlib.FinTupleCons.zeroAt n)), Function.Injective (Peanlib.FinTupleCons.consCF x) := by
  intro n α x
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleEtaExact.consInjRight certificate x

theorem exact_156704aedd3d : ∀ {n : Nat} {α : Sort u} (j : Fin (n+1)) (op : α → α → α) (g : Fin (n+1) → α) (k : Fin n), k.val < j.val → Fin.contractNth j op g k = g k.castSucc := by
  intro n α j op g k h
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTupleEtaExact.contractLt certificate j op g k h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_cc17824ed056
#print axioms Peanlib.FinFunctionExact.exact_af75de74cade
#print axioms Peanlib.FinFunctionExact.exact_1116ee2323a5
#print axioms Peanlib.FinFunctionExact.exact_5878eca11340
#print axioms Peanlib.FinFunctionExact.exact_156704aedd3d
