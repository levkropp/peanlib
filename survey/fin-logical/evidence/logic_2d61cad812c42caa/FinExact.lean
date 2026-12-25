import Arithmetic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.val_eq_val := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mp ( h0 ) ))) (fun h0 => ( ( certificate ).mpr (congrArg Fin.val ( h0 )) )))

theorem exact_1 : type_of% @Fin.mk_eq_mk := by
  intro x0 x1 x2 x3 x4
  have certificate := Replay.arithmetic x0 x1 x3 ( x2 ) ( x4 )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp (congrArg Fin.val ( h0 )) )) (fun h0 => (Fin.eq_of_val_eq ( ( certificate ).mpr ( h0 ) ))))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
#print axioms Peanlib.FinLogical.exact_1
