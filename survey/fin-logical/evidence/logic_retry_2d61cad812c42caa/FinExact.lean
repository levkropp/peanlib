import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.castAdd_inj := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x1 x2.val x3.val ( x2.isLt ) ( x3.isLt )
  exact (Iff.intro (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mp (by have fin_value_equality := congrArg Fin.val ( h0 ); exact fin_value_equality) ))) (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mpr (by have fin_value_equality := congrArg Fin.val ( h0 ); exact fin_value_equality) ))))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
