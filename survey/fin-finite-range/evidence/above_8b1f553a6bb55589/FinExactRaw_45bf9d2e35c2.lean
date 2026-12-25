import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_45bf9d2e35c2 : type_of% @Fin.succAbove_ne_last := by
  intro n p i h hi
  have certificate := Replay.arithmetic n p.val i.val (p.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph p i) p.isLt i.isLt (fun e => h (Fin.eq_of_val_eq e))
  exact fun ha => hi (Fin.eq_of_val_eq (certificate.mp (congrArg Fin.val ha)))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_45bf9d2e35c2
