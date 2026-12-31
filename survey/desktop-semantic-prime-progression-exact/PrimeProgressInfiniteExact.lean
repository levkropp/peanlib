import PrimitiveExact
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Finite.Defs

namespace Peanlib.SemanticUpgrade.PrimeProgressInfinite
open Peanlib.NatPrimeProgressExact

theorem boundFin : ∀ (n : Nat) (f : Fin n → Nat), ∃ b : Nat, ∀ i, f i ≤ b := by
  intro n
  induction n with
  | zero => intro f; exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro f
    let g : Fin n → Nat := fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
    obtain ⟨b,hb⟩ := ih g
    let top : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩
    refine ⟨b+f top, ?_⟩
    intro i
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val,hi⟩
      have e : f i = g j := congrArg f (Fin.eq_of_val_eq rfl)
      exact e.symm ▸ Nat.le_trans (hb j) (Nat.le_add_right b (f top))
    · have e : i = top := Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
      exact e.symm ▸ Nat.le_add_left (f top) b

theorem unboundedNotFinite (P : Nat → Prop) (h : ∀ m : Nat, ∃ n : Nat, P n ∧ m < n) :
    ¬ Finite {n : Nat // P n} := by
  intro fin
  cases fin with
  | @intro n e =>
    obtain ⟨b,hb⟩ := boundFin n (fun i => (e.invFun i).val)
    obtain ⟨p,hp,hgt⟩ := h b
    let w : {n : Nat // P n} := ⟨p,hp⟩
    have eq : (e.invFun (e.toFun w)).val = p := congrArg (fun x : Subtype P => x.val) (e.left_inv w)
    have hp' : p ≤ b := Eq.mp (congrArg (fun t : Nat => t ≤ b) eq) (hb (e.toFun w))
    exact Nat.not_lt_of_ge hp' hgt

theorem exact : ∀ {k : Nat}, k ≠ 0 → ¬ Finite {p : Nat // PrimeCF p ∧ p % k = 1 % k} := by
  intro k hk
  apply unboundedNotFinite
  intro m
  obtain ⟨p,hp,hgt,hm⟩ := Peanlib.PrimeProgressExact.progression m hk
  exact ⟨p,⟨hp,hm⟩,hgt⟩

#print axioms boundFin
#print axioms unboundedNotFinite
#print axioms exact
end Peanlib.SemanticUpgrade.PrimeProgressInfinite
