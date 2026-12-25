import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_dedcd0ec6e6b : ∀ {n : Nat} (h : Fin.last (n+1) ≠ (⟨0%(n+2), Nat.mod_lt 0 (Nat.zero_lt_succ (n+1))⟩ : Fin (n+2))), (Peanlib.FinAboveSupport.predClean (Fin.last (n+1)) (Nat.zero_lt_succ n)) = Fin.last n := by
  intro n h
  have certificate := Replay.arithmetic n (Peanlib.FinAboveSupport.predClean (Fin.last (n+1)) (Nat.zero_lt_succ n)).val (Peanlib.FinAboveSupport.predCleanGraph (Fin.last (n+1)) (Nat.zero_lt_succ n))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_dedcd0ec6e6b
