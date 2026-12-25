import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_a1b5a0c81781 : ∀ {n : Nat} [inst : NeZero n] {p : Fin (n+1)}, p ≠ (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) → p.succAbove (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) = (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) := by
  intro n inst p h
  have certificate := Replay.arithmetic p.val (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val (p.succAbove (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)).val (Peanlib.FinAboveSupport.aboveGraph p (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n))  (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))
  exact Fin.eq_of_val_eq ((certificate.mpr (Nat.zero_mod n)).trans (Nat.zero_mod _).symm)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_a1b5a0c81781
