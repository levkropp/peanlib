import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinGcdRaw
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.lt_last_iff_ne_last := by
  intro x0 x1
  have certificate := Replay.arithmetic x0 x1.val ( x1.isLt )
  exact (Iff.intro (fun h0 => (fun h1 => ( ( certificate ).mp ( h0 ) ) (by have fin_value_equality := congrArg Fin.val ( h1 ); exact fin_value_equality))) (fun h0 => ( ( certificate ).mpr (fun h1 => ( h0 ) (Fin.eq_of_val_eq ( h1 ))) )))
end Peanlib.FinGcdRaw
#print axioms Peanlib.FinGcdRaw.exact_0
