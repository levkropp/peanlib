import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_98ffb2044ac7 : type_of% @Fin.succAbove_castSucc_of_lt := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (p.castSucc.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph p.castSucc i) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_98ffb2044ac7
