import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGraphs
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.val_add_eq_of_add_lt := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1.val x2.val (((x1.val) + (x2.val)) % (x0)) (Peanlib.SubgraphSupport.modGraph ((x1.val) + (x2.val)) (x0)) ( x1.isLt ) ( x2.isLt ) ( x3 )
  exact ( certificate )

end Peanlib.FinGraphs
#print axioms Peanlib.FinGraphs.exact_0
