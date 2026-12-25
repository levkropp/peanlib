import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Clamp
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ (n m : Nat) (h : m ≤ n), (⟨min n m,Nat.lt_succ_of_le (Nat.le_of_eq ((Peanlib.SubgraphSupport.minGraph n m).2 h))⟩: Fin (m+1)) = Fin.last m := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1 (min (x0) (x1)) (Peanlib.SubgraphSupport.minGraph (x0) (x1)) ( x2 )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
