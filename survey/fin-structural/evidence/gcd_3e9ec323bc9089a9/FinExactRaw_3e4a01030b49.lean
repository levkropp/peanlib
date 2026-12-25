import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_3e4a01030b49 : type_of% @Fin.cast_injective := by
  intro x0 x1 x2 x3 x4 x5
  have certificate := Replay.arithmetic x0 x1 x3.val x4.val ( x2 ) ( x3.isLt ) ( x4.isLt ) (by have fin_value_equality := congrArg Fin.val ( x5 ); exact fin_value_equality)
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_3e4a01030b49
