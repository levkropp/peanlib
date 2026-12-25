import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_b69f7c99e4af : type_of% @Fin.succAbove_right_injective := by
  intro n p i j h
  have certificate := Replay.arithmetic p.val i.val j.val (p.succAbove i).val (p.succAbove j).val (Peanlib.FinAboveSupport.aboveGraph p i) (Peanlib.FinAboveSupport.aboveGraph p j) (congrArg Fin.val h)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_b69f7c99e4af
