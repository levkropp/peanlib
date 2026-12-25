import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_45794ee3e20b : type_of% @Fin.succAbove_inj := by
  intro n p i j
  have certificate := Replay.arithmetic p.val i.val j.val (p.succAbove i).val (p.succAbove j).val (Peanlib.FinAboveSupport.aboveGraph p i) (Peanlib.FinAboveSupport.aboveGraph p j)
  exact Iff.intro (fun h => Fin.eq_of_val_eq (certificate.mp (congrArg Fin.val h))) (fun h => Fin.eq_of_val_eq (certificate.mpr (congrArg Fin.val h)))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_45794ee3e20b
