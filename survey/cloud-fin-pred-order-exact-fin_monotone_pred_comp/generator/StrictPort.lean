import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.CloudFinCastPredStrict
universe u
theorem strictCastPredComp : ∀ {n : Nat} {α : Type u} [Preorder α] {f : α → Fin (n+1)}
    (hf : ∀ a, f a ≠ Fin.last n),
    (∀ ⦃a b : α⦄, a < b → (f a).val < (f b).val) →
    (∀ ⦃a b : α⦄, a < b → (f a).val < (f b).val) := by
  intro n α inst f hf hm a b h
  have c := Replay.arithmetic n (f a).val (f b).val (f a).isLt (f b).isLt
    (fun he => hf a (Fin.eq_of_val_eq he)) (fun he => hf b (Fin.eq_of_val_eq he))
  exact c.mpr (hm h)
end Peanlib.CloudFinCastPredStrict
#print axioms Peanlib.CloudFinCastPredStrict.strictCastPredComp
