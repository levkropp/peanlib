import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_3327c23b0f7e : ∀ {m n : Nat} [im : NeZero m] [in_ : NeZero n] (h : m=n), Fin.cast h (⟨0%m,Nat.mod_lt 0 (Nat.pos_of_ne_zero im.out)⟩ : Fin m).rev = (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero in_.out)⟩ : Fin n).rev := by
  intro m n im in_ h
  have certificate := Replay.arithmetic m n
  exact by cases certificate h; exact Fin.eq_of_val_eq rfl
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_3327c23b0f7e
