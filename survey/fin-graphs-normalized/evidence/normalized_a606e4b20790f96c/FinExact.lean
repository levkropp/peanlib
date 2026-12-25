import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n m : Nat} (h:m=n) (k:Nat) (hk:k<m), (⟨k,h ▸ hk⟩:Fin n)=⟨k,h ▸ hk⟩ := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1 x3 ( x2 ) ( x4 )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
