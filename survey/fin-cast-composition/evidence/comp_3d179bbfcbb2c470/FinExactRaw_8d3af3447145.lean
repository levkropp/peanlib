import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8d3af3447145 : type_of% @Fin.succAbove_castPred_of_lt := by
  intro n p i h
  have certificate := Replay.arithmetic p.val i.val (p.succAbove (⟨i.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩ : Fin n)).val (Peanlib.FinAboveSupport.aboveGraph p (⟨i.val,Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩ : Fin n)) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_8d3af3447145
