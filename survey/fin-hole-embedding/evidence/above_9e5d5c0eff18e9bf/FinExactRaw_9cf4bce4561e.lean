import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_9cf4bce4561e : type_of% @Fin.succAbove_ne := by
  intro n p i
  have certificate := Replay.arithmetic p.val i.val (p.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph p i)
  exact fun h => certificate (congrArg Fin.val h)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_9cf4bce4561e
