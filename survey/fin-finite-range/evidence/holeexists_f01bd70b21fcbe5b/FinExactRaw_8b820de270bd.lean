import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_8b820de270bd : type_of% @Fin.exists_succAbove_eq_iff := by
  intro n y x
  have certificate := Replay.arithmetic n x.val y.val x.isLt y.isLt
  exact Iff.intro (fun ⟨z,h⟩ e => certificate.2 z.val (y.succAbove z).val (Peanlib.FinAboveSupport.aboveGraph y z) ((congrArg Fin.val h).trans (congrArg Fin.val e))) (fun h => by obtain ⟨z,hz,ha⟩ := certificate.1 (fun e => h (Fin.eq_of_val_eq e)); exact ⟨⟨z,hz⟩, Fin.eq_of_val_eq (ha _ (y.succAbove ⟨z,hz⟩).isLt (Peanlib.FinAboveSupport.aboveGraph y ⟨z,hz⟩))⟩)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_8b820de270bd
