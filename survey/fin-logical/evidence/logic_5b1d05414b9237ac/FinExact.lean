import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.natAdd_inj := by
  intro x0 x1 x2 x3
  have certificate := Replay.arithmetic x0 x1 x2.val x3.val ( x2.isLt ) ( x3.isLt )
  exact (Iff.intro (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mp (congrArg Fin.val ( h0 )) ))) (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mpr (congrArg Fin.val ( h0 )) ))))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
