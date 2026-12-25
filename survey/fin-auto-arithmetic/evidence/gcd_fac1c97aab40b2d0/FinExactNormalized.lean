import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinGcdNormalized
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {_x0 : Nat} {_x1 : Fin _x0} {_x2 : Fin (Nat.succ _x0)} (_x3 : (¬ (_x2 = (⟨((0:Nat) % (Nat.succ _x0)), (Nat.mod_lt (0:Nat) (Nat.succ_pos _x0))⟩ : Fin (Nat.succ _x0))))), (((_x2.val - (1:Nat)) < _x1.val) ↔ (_x2.val < (Nat.succ _x1.val))) := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ((0:Nat) % ((x0) + (1:Nat))) ((x2.val) - (1:Nat)) (Peanlib.SubgraphSupport.modGraph (0:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x2.val) (1:Nat)) ( x1.isLt ) ( x2.isLt ) (fun h0 => ( x3 ) (Fin.eq_of_val_eq ( h0 )))
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))

end Peanlib.FinGcdNormalized
#print axioms Peanlib.FinGcdNormalized.exact_0
