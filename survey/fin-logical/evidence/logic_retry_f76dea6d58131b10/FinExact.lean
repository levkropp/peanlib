import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.castLE_inj := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1 x3.val x4.val ( x2 ) ( x3.isLt ) ( x4.isLt )
  exact (Iff.intro (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mp (by have fin_value_equality := congrArg Fin.val ( h0 ); exact fin_value_equality) ))) (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mpr (by have fin_value_equality := congrArg Fin.val ( h0 ); exact fin_value_equality) ))))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
