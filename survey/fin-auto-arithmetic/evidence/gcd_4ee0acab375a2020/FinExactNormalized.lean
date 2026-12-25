import GraphSupport
import Arithmetic
import Mathlib.Algebra.Group.Fin.Basic
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} (_x1 : Fin (Nat.succ (Nat.succ _x0))), ((_x1.val < ((1:Nat) % (Nat.succ (Nat.succ _x0)))) ↔ (_x1 = (⟨((0:Nat) % (Nat.succ (Nat.succ _x0))), (Nat.mod_lt (0:Nat) (Nat.succ_pos (Nat.succ _x0)))⟩ : Fin (Nat.succ (Nat.succ _x0))))) := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ((1:Nat) % ((x0) + (2:Nat))) ((0:Nat) % ((x0) + (2:Nat))) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (2:Nat))) (Peanlib.SubgraphSupport.modGraph (0:Nat) ((x0) + (2:Nat))) ( x1.isLt )
  exact (Iff.intro (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mp ( h0 ) ))) (fun h0 => ( ( certificate ).mpr (by have fin_value_equality := congrArg Fin.val ( h0 ); exact fin_value_equality) )))

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
