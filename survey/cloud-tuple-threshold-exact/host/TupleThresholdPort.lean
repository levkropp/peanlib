import Replay
import FinCountDownward
import Mathlib.Data.Fin.Tuple.Sort
namespace Peanlib.TupleThresholdPort
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
open Peanlib.FinCountClean Peanlib.FinCountDownward
theorem thresholdLE {n : Nat} {α : Type u} {j : Fin n} {f : Fin n → α} [Preorder α] {a : α} [DecidableLE α] (h : ∀ ⦃i k : Fin n⦄, i.val ≤ k.val → f i ≤ f k) :
    j.val < count (fun i => f i ≤ a) ↔ f j ≤ a :=
  threshold Replay.exportedNegative (fun i => f i ≤ a) j (fun i k hik hi => Preorder.le_trans _ _ _ (h hik) hi)
theorem thresholdGE {n : Nat} {α : Type u} {j : Fin n} {f : Fin n → α} [Preorder α] {a : α} [DecidableLE α] (h : ∀ ⦃i k : Fin n⦄, i.val ≤ k.val → f k ≤ f i) :
    j.val < count (fun i => a ≤ f i) ↔ a ≤ f j :=
  threshold Replay.exportedNegative (fun i => a ≤ f i) j (fun i k hik hi => Preorder.le_trans _ _ _ hi (h hik))
theorem thresholdLT {n : Nat} {α : Type u} {j : Fin n} {f : Fin n → α} [Preorder α] {a : α} [DecidableLT α] (h : ∀ ⦃i k : Fin n⦄, i.val ≤ k.val → f i ≤ f k) :
    j.val < count (fun i => f i < a) ↔ f j < a :=
  threshold Replay.exportedNegative (fun i => f i < a) j (fun i k hik hi => (Preorder.lt_iff_le_not_ge _ _).mpr ⟨Preorder.le_trans _ _ _ (h hik) ((Preorder.lt_iff_le_not_ge _ _).mp hi).1, fun no => ((Preorder.lt_iff_le_not_ge _ _).mp hi).2 (Preorder.le_trans _ _ _ no (h hik))⟩)
theorem thresholdGT {n : Nat} {α : Type u} {j : Fin n} {f : Fin n → α} [Preorder α] {a : α} [DecidableLT α] (h : ∀ ⦃i k : Fin n⦄, i.val ≤ k.val → f k ≤ f i) :
    j.val < count (fun i => a < f i) ↔ a < f j :=
  threshold Replay.exportedNegative (fun i => a < f i) j (fun i k hik hi => (Preorder.lt_iff_le_not_ge _ _).mpr ⟨Preorder.le_trans _ _ _ ((Preorder.lt_iff_le_not_ge _ _).mp hi).1 (h hik), fun no => ((Preorder.lt_iff_le_not_ge _ _).mp hi).2 (Preorder.le_trans _ _ _ (h hik) no)⟩)
end Peanlib.TupleThresholdPort
#print axioms Peanlib.TupleThresholdPort.thresholdLE
#print axioms Peanlib.TupleThresholdPort.thresholdGE
#print axioms Peanlib.TupleThresholdPort.thresholdLT
#print axioms Peanlib.TupleThresholdPort.thresholdGT
