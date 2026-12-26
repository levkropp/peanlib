import FinTuplePartitions
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinSuccPredExact
open Peanlib.FinTableBase Peanlib.FinTupleIndex Peanlib.FinTuplePartitions
abbrev Cert := Peanlib.FinTupleIndex.Cert

theorem castSuccOrLast (c:Cert) {n:Nat} (i:Fin (n+1)) : (∃ j:Fin n,i=j.castSucc) ∨ i=Fin.last n := by
  cases lastPartition c i with
  | inl e => exact Or.inr e
  | inr h => obtain ⟨j,e⟩:=h;exact Or.inl ⟨j,e.symm⟩
theorem castSuccOfNe (c:Cert) {n:Nat} (x:Fin (n+1)) (h:x≠Fin.last n) : ∃ j:Fin n,j.castSucc=x := by
  cases lastPartition c x with
  | inl e => exact False.elim (h e)
  | inr h => exact h
theorem forallSucc (c:Cert) {n:Nat} (P:Fin (n+1)→Prop) : (∀ i,P i) ↔ (∀ j:Fin n,P j.castSucc) ∧ P (Fin.last n) := by
  constructor
  · intro h;exact ⟨fun i=>h _,h _⟩
  · intro h;exact (forallLast c P).mpr ⟨h.2,h.1⟩
theorem existsSucc (c:Cert) {n:Nat} (P:Fin (n+1)→Prop) : (∃ i,P i) ↔ (∃ j:Fin n,P j.castSucc) ∨ P (Fin.last n) := by
  constructor
  · intro h;cases (existsLast c P).mp h with
    | inl h => exact Or.inr h
    | inr h => exact Or.inl h
  · intro h;cases h with
    | inl h => exact (existsLast c P).mpr (Or.inr h)
    | inr h => exact (existsLast c P).mpr (Or.inl h)
end Peanlib.FinSuccPredExact
#print axioms Peanlib.FinSuccPredExact.castSuccOrLast
#print axioms Peanlib.FinSuccPredExact.castSuccOfNe
#print axioms Peanlib.FinSuccPredExact.forallSucc
#print axioms Peanlib.FinSuccPredExact.existsSucc