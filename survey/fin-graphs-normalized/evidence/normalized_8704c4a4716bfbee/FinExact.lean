import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ n : Fin 1, n = ⟨0,Nat.succ_pos 0⟩ := by
  intro x0
  have certificate := Replay.arithmetic x0.val ((0:Nat) % (1:Nat)) (Peanlib.SubgraphSupport.modGraph (0:Nat) (1:Nat)) ( x0.isLt )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
