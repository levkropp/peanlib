import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_961568a79fe4 : type_of% @Fin.succAbove_ne_last_last := by
  intro n p h
  have certificate := Replay.arithmetic n p.val (Fin.last n).val (p.succAbove (Fin.last n)).val (Peanlib.FinAboveSupport.aboveGraph p (Fin.last n)) p.isLt (Fin.last n).isLt (fun e => h (Fin.eq_of_val_eq e))
  exact Fin.eq_of_val_eq (certificate.mpr rfl)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_961568a79fe4
