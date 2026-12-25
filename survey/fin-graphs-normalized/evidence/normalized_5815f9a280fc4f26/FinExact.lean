import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGraphsNormalized
set_option maxHeartbeats 8000000
theorem exact : ∀ {n : Nat} {a : Fin n}, (⟨a.val%(n+1),Nat.mod_lt a.val (Nat.succ_pos n)⟩ : Fin (n+1)) = a.castSucc := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ((x1.val) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (x1.val) ((x0) + (1:Nat))) ( x1.isLt )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinGraphsNormalized
#print axioms Peanlib.FinGraphsNormalized.exact
