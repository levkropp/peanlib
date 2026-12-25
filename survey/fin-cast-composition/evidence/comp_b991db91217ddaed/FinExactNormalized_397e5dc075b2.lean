import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_397e5dc075b2 : ∀ {n : Nat} (p : Fin (n+1)) (h : p ≠ (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin (n+1))), (p.succAbove (Peanlib.FinAboveSupport.predClean p (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))) = (Peanlib.FinAboveSupport.predClean p (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).castSucc := by
  intro n p h
  have certificate := Replay.arithmetic p.val (Peanlib.FinAboveSupport.predClean p (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val (p.succAbove (Peanlib.FinAboveSupport.predClean p (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))).val (Peanlib.FinAboveSupport.predCleanGraph p (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) (Peanlib.FinAboveSupport.aboveGraph p (Peanlib.FinAboveSupport.predClean p (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_397e5dc075b2
