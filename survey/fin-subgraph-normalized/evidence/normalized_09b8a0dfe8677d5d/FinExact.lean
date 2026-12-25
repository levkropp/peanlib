import SubgraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinSubgraph
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {n : Nat} {a : Fin (n+1)} (_ha : a ≠ ⟨0,Nat.succ_pos n⟩), (⟨a.val-1, Nat.lt_of_le_of_lt (Nat.sub_le a.val 1) a.isLt⟩ : Fin (n+1)) = ⟨a.val-1, Nat.lt_of_le_of_lt (Nat.sub_le a.val 1) a.isLt⟩ := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ((x1.val) - (1:Nat)) (Peanlib.SubgraphSupport.subGraph (x1.val) (1:Nat)) ( x1.isLt ) (fun h0 => ( x2 ) (Fin.eq_of_val_eq ( h0 )))
  exact (Fin.eq_of_val_eq ( certificate ))

end Peanlib.FinSubgraph
#print axioms Peanlib.FinSubgraph.exact_0
