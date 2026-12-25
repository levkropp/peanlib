import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_bde85a3f9679 : ∀ {n : Nat} {a : Fin (n+2)} {b : Fin (n+1)} (ha : a ≠ (⟨0%(n+2),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin (n+2))) (hb : b ≠ (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin (n+1))) (hk : (a.succAbove b) ≠ (⟨0%(n+2),Nat.mod_lt 0 (Nat.zero_lt_succ _)⟩ : Fin (n+2))), ((Peanlib.FinAboveSupport.predClean a (Nat.pos_of_ne_zero (fun e => ha (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).succAbove (Peanlib.FinAboveSupport.predClean b (Nat.pos_of_ne_zero (fun e => hb (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))) = (Peanlib.FinAboveSupport.predClean (a.succAbove b) (Nat.pos_of_ne_zero (fun e => hk (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) := by
  intro n a b ha hb hk
  have certificate := Replay.arithmetic a.val b.val (Peanlib.FinAboveSupport.predClean a (Nat.pos_of_ne_zero (fun e => ha (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val (Peanlib.FinAboveSupport.predClean b (Nat.pos_of_ne_zero (fun e => hb (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val (a.succAbove b).val (Peanlib.FinAboveSupport.predClean (a.succAbove b) (Nat.pos_of_ne_zero (fun e => hk (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).val ((Peanlib.FinAboveSupport.predClean a (Nat.pos_of_ne_zero (fun e => ha (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))).succAbove (Peanlib.FinAboveSupport.predClean b (Nat.pos_of_ne_zero (fun e => hb (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))))).val (Peanlib.FinAboveSupport.predCleanGraph a (Nat.pos_of_ne_zero (fun e => ha (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) (Peanlib.FinAboveSupport.predCleanGraph b (Nat.pos_of_ne_zero (fun e => hb (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) (Peanlib.FinAboveSupport.aboveGraph a b) (Peanlib.FinAboveSupport.predCleanGraph (a.succAbove b) (Nat.pos_of_ne_zero (fun e => hk (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) (Peanlib.FinAboveSupport.aboveGraph (Peanlib.FinAboveSupport.predClean a (Nat.pos_of_ne_zero (fun e => ha (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))) (Peanlib.FinAboveSupport.predClean b (Nat.pos_of_ne_zero (fun e => hb (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm))))))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_bde85a3f9679
