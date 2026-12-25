import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_f1f3ea517015 : type_of% @Fin.castSucc_succAbove_castSucc := by
  intro n p i
  have certificate := Replay.arithmetic p.val i.val (p.succAbove i).val (p.castSucc.succAbove i.castSucc).val (Peanlib.FinAboveSupport.aboveGraph p i) (Peanlib.FinAboveSupport.aboveGraph p.castSucc i.castSucc)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_f1f3ea517015
