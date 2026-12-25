import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} {_x1 : Fin (Nat.succ _x0)} (_x2 : (¬ ((⟨_x1.val, (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ _x1.isLt) (Nat.le_succ _x0)))⟩ : Fin (Nat.succ (Nat.succ _x0))) = (⟨((0:Nat) % (Nat.succ (Nat.succ _x0))), (Nat.mod_lt (0:Nat) (Nat.succ_pos (Nat.succ _x0)))⟩ : Fin (Nat.succ (Nat.succ _x0)))))), ((_x1.val - (1:Nat)) < _x1.val) := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ((0:Nat) % (((x0) + (1:Nat)) + (1:Nat))) ((x1.val) - (1:Nat)) (Peanlib.SubgraphSupport.modGraph (0:Nat) (((x0) + (1:Nat)) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x1.val) (1:Nat)) ( x1.isLt ) (fun h0 => ( x2 ) (Fin.eq_of_val_eq ( h0 )))
  exact ( certificate )

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
