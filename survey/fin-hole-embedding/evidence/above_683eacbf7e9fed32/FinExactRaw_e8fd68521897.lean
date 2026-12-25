import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_e8fd68521897 : type_of% @Fin.succ_succAbove_succ := by
  intro n p i
  have certificate := Replay.arithmetic p.val i.val (p.succAbove i).val (p.succ.succAbove i.succ).val (Peanlib.FinAboveSupport.aboveGraph p i) (Peanlib.FinAboveSupport.aboveGraph p.succ i.succ)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_e8fd68521897
