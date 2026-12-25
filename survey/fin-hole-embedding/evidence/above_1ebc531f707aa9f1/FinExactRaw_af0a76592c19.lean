import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_af0a76592c19 : type_of% @Fin.lt_succAbove_iff_lt_castSucc := by
  intro n p i
  have certificate := Replay.arithmetic p.val i.val (p.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph p i)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_af0a76592c19
