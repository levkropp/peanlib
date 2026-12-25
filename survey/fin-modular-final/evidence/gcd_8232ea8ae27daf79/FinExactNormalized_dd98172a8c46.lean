import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_dd98172a8c46 : ∀ {_x0 : Nat} {_x1 : Fin (Nat.succ _x0)} (_x2 : (¬ (_x1 = (⟨((0:Nat) % (Nat.succ _x0)), (Nat.mod_lt (0:Nat) (Nat.succ_pos _x0))⟩ : Fin (Nat.succ _x0))))), ((⟨(((_x1.val - (1:Nat)) + ((1:Nat) % (Nat.succ _x0))) % (Nat.succ _x0)), (Nat.mod_lt ((_x1.val - (1:Nat)) + ((1:Nat) % (Nat.succ _x0))) (Nat.succ_pos _x0))⟩ : Fin (Nat.succ _x0)) = _x1) := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ((0:Nat) % ((x0) + (1:Nat))) ((x1.val) - (1:Nat)) ((1:Nat) % ((x0) + (1:Nat))) ((((x1.val) - (1:Nat)) + ((1:Nat) % ((x0) + (1:Nat)))) % ((x0) + (1:Nat))) ((0:Nat) - ((x0) + (1:Nat))) ((1:Nat) - ((x0) + (1:Nat))) ((((x1.val) - (1:Nat)) + ((1:Nat) % ((x0) + (1:Nat)))) - ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (0:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x1.val) (1:Nat)) (Peanlib.SubgraphSupport.modGraph (1:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.modGraph (((x1.val) - (1:Nat)) + ((1:Nat) % ((x0) + (1:Nat)))) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (0:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (1:Nat) ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (((x1.val) - (1:Nat)) + ((1:Nat) % ((x0) + (1:Nat)))) ((x0) + (1:Nat))) ( x1.isLt ) (fun h0 => ( x2 ) (Fin.eq_of_val_eq ( h0 )))
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_dd98172a8c46
