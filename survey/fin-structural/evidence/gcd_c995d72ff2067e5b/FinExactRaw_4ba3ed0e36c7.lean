import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_4ba3ed0e36c7 : type_of% @Fin.castAdd_injective := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x2.val x3.val ( x2.isLt ) ( x3.isLt ) (by have fin_value_equality := congrArg Fin.val ( x4 ); exact fin_value_equality)
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_4ba3ed0e36c7
