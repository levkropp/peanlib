import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_1d15cd8a79e2 : type_of% @Fin.succAbove_last_apply := by
  intro n i
  have certificate := Replay.arithmetic n i.val ((Fin.last n).succAbove i).val (Peanlib.FinAboveSupport.aboveGraph (Fin.last n) i) i.isLt
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_1d15cd8a79e2
