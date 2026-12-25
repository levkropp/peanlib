import SubgraphSupport
import Arithmetic
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinSubgraph
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.lt_rev_iff := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ((x0) - ((x2.val) + (1:Nat))) ((x0) - ((x1.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x2.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x1.val) + (1:Nat))) ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))

end Peanlib.FinSubgraph
#print axioms Peanlib.FinSubgraph.exact_0
