import VectorOrderPort
import Mathlib.Order.Fin.Tuple
namespace Peanlib.CloudFinVectorResidual
open Peanlib.CloudFinVectorOrder Peanlib.CloudFinSuccOrder
universe u
set_option linter.unusedVariables false

-- The PA zero/successor partition is specialized to the one-element domain,
-- and its successor branch is impossible since Fin 0 has no numeral.
theorem singletonIndex (i : Fin 1) : i = zeroAt 0 := by
  cases splitFin i with
  | inl h => exact h
  | inr h =>
    obtain ⟨j,e⟩ := h
    exact False.elim (Nat.not_lt_zero _ j.isLt)

theorem monoEmpty : ∀ {α : Type u} [Preorder α] {a : α},
    WAll (· ≤ ·) (consCF a (Fin.elim0 : Fin 0 → α)) := by
  intro α inst a i j h
  rw [singletonIndex i, singletonIndex j]

theorem strictMonoEmpty : ∀ {α : Type u} [Preorder α] {a : α},
    RAll (· < ·) (consCF a (Fin.elim0 : Fin 0 → α)) := by
  intro α inst a i j h
  rw [singletonIndex i, singletonIndex j] at h
  exact False.elim (Nat.lt_irrefl _ h)

theorem antiEmpty : ∀ {α : Type u} [Preorder α] {a : α},
    WAll (fun x y => y ≤ x) (consCF a (Fin.elim0 : Fin 0 → α)) := by
  intro α inst a i j h
  rw [singletonIndex i, singletonIndex j]

theorem strictAntiEmpty : ∀ {α : Type u} [Preorder α] {a : α},
    RAll (fun x y => y < x) (consCF a (Fin.elim0 : Fin 0 → α)) := by
  intro α inst a i j h
  rw [singletonIndex i, singletonIndex j] at h
  exact False.elim (Nat.lt_irrefl _ h)

-- Full dependent lex relation, including arbitrary fibre types and relation.
-- Least differing index splits at zero; the positive case transports all
-- previous indices and the witness through the certified predecessor bound.
abbrev lexCF {n : Nat} {α : Fin n → Type u}
    (s : ∀ {i : Fin n}, α i → α i → Prop)
    (x y : ∀ i, α i) : Prop :=
  ∃ i, (∀ j, j.val < i.val → x j = y j) ∧ s (x i) (y i)

theorem lexCons : ∀ {n : Nat} {α : Fin (n+1) → Type u}
    {x0 y0 : α (zeroAt n)} {x y : ∀ i : Fin n, α i.succ}
    (s : ∀ {i : Fin (n+1)}, α i → α i → Prop),
    lexCF (@s) (depConsCF x0 x) (depConsCF y0 y) ↔
      s x0 y0 ∨ x0 = y0 ∧ lexCF (@fun i : Fin n => @s i.succ) x y := by
  intro n α x0 y0 x y s
  constructor
  · intro h
    obtain ⟨i,hi,hs⟩ := h
    cases splitFin i with
    | inl e =>
      subst i
      exact Or.inl hs
    | inr e =>
      obtain ⟨k,ek⟩ := e
      subst i
      exact Or.inr ⟨hi (zeroAt n) (Nat.succ_pos _),
        ⟨k,fun l hl => hi l.succ (Nat.succ_lt_succ hl),hs⟩⟩
  · intro h
    cases h with
    | inl h0 =>
      exact ⟨zeroAt n,fun j hj => False.elim (Nat.not_lt_zero _ hj),h0⟩
    | inr htail =>
      obtain ⟨h0,k,hk,hs⟩ := htail
      refine ⟨k.succ,?_,hs⟩
      intro j hj
      cases splitFin j with
      | inl e =>
        subst j
        exact h0
      | inr e =>
        obtain ⟨l,el⟩ := e
        subst j
        exact hk l (predBound hj)

end Peanlib.CloudFinVectorResidual
#print axioms Peanlib.CloudFinVectorResidual.singletonIndex
#print axioms Peanlib.CloudFinVectorResidual.monoEmpty
#print axioms Peanlib.CloudFinVectorResidual.strictMonoEmpty
#print axioms Peanlib.CloudFinVectorResidual.antiEmpty
#print axioms Peanlib.CloudFinVectorResidual.strictAntiEmpty
#print axioms Peanlib.CloudFinVectorResidual.lexCons
