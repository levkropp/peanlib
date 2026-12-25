import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_0f28836258a5 : ∀ {_x0 : Nat} {_x1 : Fin (Nat.succ _x0)} {_x2 : Fin (Nat.succ _x0)} (_x3 : (¬ (_x1 = (⟨((0:Nat) % (Nat.succ _x0)), (Nat.mod_lt (0:Nat) (Nat.succ_pos _x0))⟩ : Fin (Nat.succ _x0))))) (_x4 : (¬ (_x2 = (⟨_x0, (Nat.lt_succ_of_le (Nat.le_refl _x0))⟩ : Fin (Nat.succ _x0))))), (((_x1.val - (1:Nat)) < _x2.val) ↔ (_x1.val ≤ _x2.val)) := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1.val x2.val ((0:Nat) % ((x0) + (1:Nat))) ((x1.val) - (1:Nat)) ((0:Nat) - ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (0:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x1.val) (1:Nat)) (Peanlib.SubgraphSupport.subGraph (0:Nat) ((x0) + (1:Nat))) ( x1.isLt ) ( x2.isLt ) (fun h0 => ( x3 ) (Fin.eq_of_val_eq ( h0 ))) (fun h0 => ( x4 ) (Fin.eq_of_val_eq ( h0 )))
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_0f28836258a5
