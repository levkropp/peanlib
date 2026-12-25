import SubgraphSupport
import Arithmetic
import Mathlib.Data.Fin.Rev
namespace Peanlib.FinSubgraph
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.rev_ne_iff := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ((x0) - ((x1.val) + (1:Nat))) ((x0) - ((x2.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x1.val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (x0) ((x2.val) + (1:Nat))) ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => (fun h1 => ( ( certificate ).mp (fun h1 => ( h0 ) (Fin.eq_of_val_eq ( h1 ))) ) (by have fin_value_equality := congrArg Fin.val ( h1 ); exact fin_value_equality))) (fun h0 => (fun h1 => ( ( certificate ).mpr (fun h1 => ( h0 ) (Fin.eq_of_val_eq ( h1 ))) ) (by have fin_value_equality := congrArg Fin.val ( h1 ); exact fin_value_equality))))

end Peanlib.FinSubgraph
#print axioms Peanlib.FinSubgraph.exact_0
