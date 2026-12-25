import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_0b95f9bb15e4 : type_of% @Fin.succAbove_castSucc_self := by
  intro n i
  have certificate := Replay.arithmetic i.val (i.castSucc.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph i.castSucc i)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_0b95f9bb15e4
