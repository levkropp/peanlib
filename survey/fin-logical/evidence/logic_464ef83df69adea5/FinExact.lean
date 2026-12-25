import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinLogical
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.succ_ne_last_iff := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ( x1.isLt )
  exact (Iff.intro (fun h0 => (fun h1 => ( ( certificate ).mp (fun h1 => ( h0 ) (Fin.eq_of_val_eq ( h1 ))) ) (congrArg Fin.val ( h1 )))) (fun h0 => (fun h1 => ( ( certificate ).mpr (fun h1 => ( h0 ) (Fin.eq_of_val_eq ( h1 ))) ) (congrArg Fin.val ( h1 )))))

end Peanlib.FinLogical
#print axioms Peanlib.FinLogical.exact_0
