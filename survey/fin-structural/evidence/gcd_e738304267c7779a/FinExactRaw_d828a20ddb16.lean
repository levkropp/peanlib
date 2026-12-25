import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_d828a20ddb16 : type_of% @Fin.rightInverse_cast := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1 x3.val ( x2 ) ( x3.isLt )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_d828a20ddb16
