import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_e24a8d454b11 : ∀ {_x0 : Nat} {_x1 : Fin (Nat.succ _x0)} {_x2 : Fin (Nat.succ _x0)} (_x3 : (¬ ((⟨_x1.val, (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ _x1.isLt) (Nat.le_succ _x0)))⟩ : Fin (Nat.succ (Nat.succ _x0))) = (⟨((0:Nat) % (Nat.succ (Nat.succ _x0))), (Nat.mod_lt (0:Nat) (Nat.succ_pos (Nat.succ _x0)))⟩ : Fin (Nat.succ (Nat.succ _x0)))))), (((_x1.val - (1:Nat)) < _x2.val) ↔ (_x1.val ≤ _x2.val)) := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ((0:Nat) % (((x0) + (1:Nat)) + (1:Nat))) ((x1.val) - (1:Nat)) ((0:Nat) - (((x0) + (1:Nat)) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (0:Nat) (((x0) + (1:Nat)) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x1.val) (1:Nat)) (Peanlib.SubgraphSupport.subGraph (0:Nat) (((x0) + (1:Nat)) + (1:Nat))) ( x1.isLt ) ( x2.isLt ) (fun h0 => ( x3 ) (Fin.eq_of_val_eq ( h0 )))
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_e24a8d454b11
