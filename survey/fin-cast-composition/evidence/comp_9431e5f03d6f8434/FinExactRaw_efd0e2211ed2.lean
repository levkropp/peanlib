import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_efd0e2211ed2 : type_of% @Fin.succAbove_castPred_self := by
  intro n p h
  have certificate := Replay.arithmetic p.val (p.succAbove (⟨p.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n)).val (Peanlib.FinAboveSupport.aboveGraph p (⟨p.val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_efd0e2211ed2
