import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_6e1aed4dac9c : type_of% @Fin.succAbove_lt_succAbove_iff := by
  intro n p i j
  have certificate := Replay.arithmetic p.val i.val j.val (p.succAbove i).val (p.succAbove j).val (Peanlib.FinAboveSupport.aboveGraph p i) (Peanlib.FinAboveSupport.aboveGraph p j)
  exact certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_6e1aed4dac9c
