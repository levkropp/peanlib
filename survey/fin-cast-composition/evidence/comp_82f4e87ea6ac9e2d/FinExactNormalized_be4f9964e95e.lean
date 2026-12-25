import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_be4f9964e95e : ∀ {n : Nat} (x : Fin n) (y : Fin (n+1)) (h : y.val ≤ x.val) (h2 : (y.succAbove x) ≠ (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin (n+1))), (Peanlib.FinAboveSupport.predClean (y.succAbove x) (Nat.pos_of_ne_zero (fun e => h2 (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) = x := by
  intro n x y h h2
  have certificate := Replay.arithmetic y.val x.val (y.succAbove x).val (Peanlib.FinAboveSupport.predClean (y.succAbove x) (Nat.pos_of_ne_zero (fun e => h2 (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val (Peanlib.FinAboveSupport.aboveGraph y x) h (Peanlib.FinAboveSupport.predCleanGraph (y.succAbove x) (Nat.pos_of_ne_zero (fun e => h2 (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_be4f9964e95e
