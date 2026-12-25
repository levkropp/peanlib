import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f13f6e7e677f : ∀ {n : Nat} (x : Fin n) (y : Fin (n+1)) (h : x.val<y.val) (h2 : (y.succAbove x) ≠ Fin.last n), (⟨(y.succAbove x).val,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (y.succAbove x).isLt) (fun e => h2 (Fin.eq_of_val_eq e))⟩ : Fin n) = x := by
  intro n x y h h2
  have certificate := Replay.arithmetic y.val x.val (y.succAbove x).val (Peanlib.FinAboveSupport.aboveGraph y x) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_f13f6e7e677f
