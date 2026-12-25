import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_0b9fa77f0c4b : type_of% @Fin.succAbove_of_castSucc_lt := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (p.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph p i) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_0b9fa77f0c4b
