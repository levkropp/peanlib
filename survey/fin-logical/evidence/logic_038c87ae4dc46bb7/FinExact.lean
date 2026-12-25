import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.castSucc_ne_last := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ( x1.isLt )
  exact (fun h0 => ( certificate ) (congrArg Fin.val ( h0 )))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
