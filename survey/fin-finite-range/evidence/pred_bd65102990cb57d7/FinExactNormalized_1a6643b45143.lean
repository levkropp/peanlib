import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_1a6643b45143 : ∀ {n : Nat} [inst : NeZero n] {i : Fin (n+1)} (h : i ≠ (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))), (Peanlib.FinAboveSupport.predAboveClean (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i) = (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod (n+1)).symm))))) := by
  intro n inst i h
  have certificate := Replay.arithmetic (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val i.val (Peanlib.FinAboveSupport.predAboveClean (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i).val (Peanlib.FinAboveSupport.predClean i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod (n+1)).symm))))).val (Peanlib.FinAboveSupport.predAboveGraph (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i) (Nat.zero_mod n) (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod (n+1)).symm)))) (Peanlib.FinAboveSupport.predCleanGraph i (Nat.pos_of_ne_zero (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod (n+1)).symm)))))
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_1a6643b45143
