import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_8154042580ba : type_of% @Fin.exists_succAbove_eq := by
  intro n x y h
  have certificate := Replay.arithmetic n x.val y.val x.isLt y.isLt
  exact (fun h => by obtain ⟨z,hz,ha⟩ := certificate.1 (fun e => h (Fin.eq_of_val_eq e)); exact ⟨⟨z,hz⟩, Fin.eq_of_val_eq (ha _ (y.succAbove ⟨z,hz⟩).isLt (Peanlib.FinAboveSupport.aboveGraph y ⟨z,hz⟩))⟩) h
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_8154042580ba
