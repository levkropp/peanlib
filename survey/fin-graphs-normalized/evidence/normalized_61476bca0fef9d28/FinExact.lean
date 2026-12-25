import GraphSupport
import Arithmetic
import Mathlib.Combinatorics.Enumerative.Composition
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n : Nat} (_h : 0<n) (i : Fin n), (⟨0+i.val, (Nat.zero_add i.val).symm ▸ i.isLt⟩ : Fin n)=i := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x2.val ( x1 ) ( x2.isLt )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
