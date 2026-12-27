import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Order.Fin.Tuple
namespace Peanlib.CloudFinRemoveOrder
universe u
abbrev RAll {α : Type u} [Preorder α] {n : Nat} (f : Fin n → α) :=
    ∀ ⦃a b : Fin n⦄, a.val < b.val → f a < f b

theorem strictRemove : ∀ {α : Type u} [Preorder α] {n : Nat} {f : Fin (n+1) → α},
    RAll f → (i : Fin (n+1)) → RAll (fun j : Fin n => f (i.succAbove j)) := by
  intro α inst n f hf i a b hab
  exact hf (Replay.arithmetic i.val a.val b.val (i.succAbove a).val (i.succAbove b).val
    (Peanlib.FinAboveSupport.aboveGraph i a) (Peanlib.FinAboveSupport.aboveGraph i b) hab)
end Peanlib.CloudFinRemoveOrder
#print axioms Peanlib.CloudFinRemoveOrder.strictRemove
