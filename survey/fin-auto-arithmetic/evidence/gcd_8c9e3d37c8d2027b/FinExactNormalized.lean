import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat}, ((⟨(Nat.succ ((1:Nat) % (Nat.succ (Nat.succ _x0)))), (Nat.succ_lt_succ (Nat.mod_lt (1:Nat) (Nat.succ_pos (Nat.succ _x0))))⟩ : Fin (Nat.succ (Nat.succ (Nat.succ _x0)))) = (⟨((2:Nat) % (Nat.succ (Nat.succ (Nat.succ _x0)))), (Nat.mod_lt (2:Nat) (Nat.succ_pos (Nat.succ (Nat.succ _x0))))⟩ : Fin (Nat.succ (Nat.succ (Nat.succ _x0))))) := by
  intro x0
  have certificate := Replay.arithmetic x0 ((1:Nat) % ((x0) + (2:Nat))) ((2:Nat) % (((x0) + (2:Nat)) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (2:Nat))) (Peanlib.SubgraphSupport.modGraph (2:Nat) (((x0) + (2:Nat)) + (1:Nat)))
  exact (Fin.eq_of_val_eq ( certificate ))

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
