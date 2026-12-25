import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ n : Nat, (⟨0,Nat.succ_pos (n+1)⟩: Fin (n+2)) = ⟨0,Nat.succ_pos (n+1)⟩ := by
  intro x0
  have certificate := Replay.arithmetic x0 ((0:Nat) % ((x0) + (1:Nat))) ((0:Nat) % (((x0) + (1:Nat)) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (0:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (0:Nat) (((x0) + (1:Nat)) + (1:Nat)))
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
