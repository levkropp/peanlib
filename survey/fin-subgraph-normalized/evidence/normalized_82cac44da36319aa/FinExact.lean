import SubgraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinSubgraph
set_option maxHeartbeats 8000000
theorem exact_0 : ∀ {n : Nat} {j : Fin n} {i : Fin (n+1)} (_hi : i ≠ ⟨0,Nat.succ_pos n⟩), j.val < i.val-1 ↔ j.val+1 < i.val := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val ((x2.val) - (1:Nat)) (Peanlib.SubgraphSupport.subGraph (x2.val) (1:Nat)) ( x1.isLt ) ( x2.isLt ) (fun h0 => ( x3 ) (Fin.eq_of_val_eq ( h0 )))
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))

end Peanlib.FinSubgraph
#print axioms Peanlib.FinSubgraph.exact_0
