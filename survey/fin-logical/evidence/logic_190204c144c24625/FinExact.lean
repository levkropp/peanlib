import Arithmetic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.le_iff_val_le_val := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))

theorem exact_1 : type_of% @Fin.val_fin_le := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))

theorem exact_2 : type_of% @Fin.castSucc_le_castSucc_iff := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => ( ( certificate ).mp ( h0 ) )) (fun h0 => ( ( certificate ).mpr ( h0 ) )))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
#print axioms Peanlib.FinLogical.exact_1
#print axioms Peanlib.FinLogical.exact_2
