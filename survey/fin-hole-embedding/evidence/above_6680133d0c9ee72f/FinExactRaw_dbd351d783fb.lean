import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
theorem exact_dbd351d783fb : type_of% @Fin.succAbove_succ_self := by
  intro n i
  have certificate := Replay.arithmetic i.val (i.succ.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph i.succ i)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_dbd351d783fb
