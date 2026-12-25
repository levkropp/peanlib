import SubgraphSupport
import Arithmetic
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinSubgraph
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.add_rev_cast := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val (((x0) + (1:Nat)) - ((x1.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph ((x0) + (1:Nat)) ((x1.val) + (1:Nat))) ( x1.isLt )
  exact ( certificate )

end Peanlib.FinSubgraph
#print axioms Peanlib.FinSubgraph.exact_0
