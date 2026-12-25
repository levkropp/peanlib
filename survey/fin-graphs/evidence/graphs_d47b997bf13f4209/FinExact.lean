import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGraphs
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.cast_val_eq_self := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ((x1.val) % (x0)) (Peanlib.SubgraphSupport.modGraph (x1.val) (x0)) ( x1.isLt )
  exact (Fin.eq_of_val_eq ( certificate ))

end Peanlib.FinGraphs
#print axioms Peanlib.FinGraphs.exact_0
