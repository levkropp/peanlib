import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a9b514c66ed3 : ∀ {n : Nat} (p i : Fin (n+1)) (h : i.val ≤ p.val) (hi : i ≠ (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin (n+1))), (p.succAbove (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => hi (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))) = (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => hi (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).castSucc := by
  intro n p i h hi
  have certificate := Replay.arithmetic p.val i.val (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => hi (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val (p.succAbove (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => hi (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))).val (Peanlib.FinAboveSupport.predCleanGraph i (Nat.pos_of_ne_zero (fun e => hi (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) (Peanlib.FinAboveSupport.aboveGraph p (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => hi (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))) h
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_a9b514c66ed3
