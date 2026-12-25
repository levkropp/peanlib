import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinBounded
set_option maxHeartbeats 8000000
theorem exact_0 : type_of% @Fin.succ_le_or_le_castSucc := by
  intro x0 x1 x2
  have certificate := Replay.arithmetic x0 x1.val x2.val ( x1.isLt ) ( x2.isLt )
  exact ((Decidable.em _).elim (fun h0 => Or.inl ( h0 )) (fun b0 => Or.inr ( ( certificate ) b0 )))

end Peanlib.FinBounded
#print axioms Peanlib.FinBounded.exact_0
