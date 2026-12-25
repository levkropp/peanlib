import SubgraphSupport
import Arithmetic
import Mathlib.Data.PNat.Defs
namespace Peanlib.FinSubgraph
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @PNat.natPred_eq_pred := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 ((x0) - (1:Nat)) (Peanlib.SubgraphSupport.subGraph (x0) (1:Nat)) ( x1 )
  exact ( certificate )

end Peanlib.FinSubgraph
#print axioms Peanlib.FinSubgraph.exact_0
