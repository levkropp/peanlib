import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.ne_iff_vne := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt )
  exact (Iff.intro (fun h0 => (fun h1 => ( ( certificate ).mp (fun h1 => ( h0 ) (Fin.eq_of_val_eq ( h1 ))) ) ( h1 ))) (fun h0 => (fun h1 => ( ( certificate ).mpr (fun h1 => ( h0 ) ( h1 )) ) (congrArg Fin.val ( h1 )))))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
