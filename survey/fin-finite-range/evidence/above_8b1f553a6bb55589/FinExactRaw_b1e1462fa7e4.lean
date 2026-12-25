import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_b1e1462fa7e4 : type_of% @Fin.succAbove_eq_last_iff := by
  intro n p i h
  have certificate := Replay.arithmetic n p.val i.val (p.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph p i) p.isLt i.isLt (fun e => h (Fin.eq_of_val_eq e))
  exact Iff.intro (fun h => Fin.eq_of_val_eq (certificate.mp (congrArg Fin.val h))) (fun h => Fin.eq_of_val_eq (certificate.mpr (congrArg Fin.val h)))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_b1e1462fa7e4
