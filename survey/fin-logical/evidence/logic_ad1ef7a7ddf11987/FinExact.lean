import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.coe_castPred := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ( x1.isLt ) (fun h0 => ( x2 ) (Fin.eq_of_val_eq ( h0 )))
  exact ( certificate )

theorem exact_1 : type_of% @Fin.castSucc_castPred := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val ( x1.isLt ) (fun h0 => ( x2 ) (Fin.eq_of_val_eq ( h0 )))
  exact (Fin.eq_of_val_eq ( certificate ))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
#print axioms Peanlib.FinLogical.exact_1
