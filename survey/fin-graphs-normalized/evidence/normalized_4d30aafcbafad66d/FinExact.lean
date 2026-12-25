import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ n : Nat, (⟨n%(n+1),Nat.mod_lt n (Nat.succ_pos n)⟩ : Fin (n+1)) = Fin.last n := by
  intro x0
  have certificate := Replay.arithmetic x0 ((x0) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (x0) ((x0) + (1:Nat)))
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
