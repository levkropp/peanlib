import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} {_x1 : Fin (Nat.succ _x0)} (_x2 : (¬ (_x1 = (⟨_x0, (Nat.lt_succ_of_le (Nat.le_refl _x0))⟩ : Fin (Nat.succ _x0))))), ((⟨(Nat.succ _x1.val), (Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ _x1.isLt) (fun h => _x2 (Fin.eq_of_val_eq h))))⟩ : Fin (Nat.succ _x0)) = (⟨((_x1.val + ((1:Nat) % (Nat.succ _x0))) % (Nat.succ _x0)), (Nat.mod_lt (_x1.val + ((1:Nat) % (Nat.succ _x0))) (Nat.succ_pos _x0))⟩ : Fin (Nat.succ _x0))) := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ((1:Nat) % ((x0) + (1:Nat))) (((x1.val) + ((1:Nat) % ((x0) + (1:Nat)))) % ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph ((x1.val) + ((1:Nat) % ((x0) + (1:Nat)))) ((x0) + (1:Nat))) ( x1.isLt ) (fun h0 => ( x2 ) (Fin.eq_of_val_eq ( h0 )))
  exact (Fin.eq_of_val_eq ( certificate ))

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
