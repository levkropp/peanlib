import SubgraphSupport
import Arithmetic
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinSubgraph
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.cast_rev := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1 x2.val ((x0) - ((x2.val) + (1:Nat))) ((x1) - ((x2.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x2.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x1) ((x2.val) + (1:Nat))) ( x2.isLt ) ( x3 )
  exact (Fin.eq_of_val_eq ( certificate ))

end Peanlib.FinSubgraph
#print axioms Peanlib.FinSubgraph.exact_0
