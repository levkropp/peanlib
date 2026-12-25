import Arithmetic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.SuccPredOrder
namespace Peanlib.FinLinear
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.cast_eq_self := by
  intro x0 x1
  apply Fin.eq_of_val_eq
  exact Replay.arithmetic x0 x1.val x1.isLt

theorem exact_1 : type_of% @Fin.castAddEmb_apply := by
  intro x0 x1 x2
  apply Fin.eq_of_val_eq
  exact Replay.arithmetic x0 x2.val x2.isLt

theorem exact_2 : type_of% @Fin.castSuccEmb_apply := by
  intro x0 x1
  apply Fin.eq_of_val_eq
  exact Replay.arithmetic x0 x1.val x1.isLt

theorem exact_3 : type_of% @Fin.castSucc_castAdd := by
  intro x0 x1 x2
  apply Fin.eq_of_val_eq
  exact Replay.arithmetic x0 x2.val x2.isLt

end Peanlib.FinLinear
#print axioms Peanlib.FinLinear.exact_0
#print axioms Peanlib.FinLinear.exact_1
#print axioms Peanlib.FinLinear.exact_2
#print axioms Peanlib.FinLinear.exact_3
