import SubgraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinSubgraph
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ n : Nat, (Fin.last n).rev = ⟨0,Nat.succ_pos n⟩ := by
  intro x0
  have certificate := Replay.arithmetic x0 (((x0) + (1:Nat)) - ((x0) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((x0) + (1:Nat)) ((x0) + (1:Nat)))
  exact (Fin.eq_of_val_eq ( certificate ))

end Peanlib.FinSubgraph
#print axioms Peanlib.FinSubgraph.exact_0
