import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_d18abb370fa6 : ∀ {n : Nat} [inst : NeZero n] {p : Fin n}, (Peanlib.FinAboveSupport.predAboveClean p (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))) = (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) := by
  intro n inst p
  have certificate := Replay.arithmetic p.val (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)).val (Peanlib.FinAboveSupport.predAboveClean p (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))).val (Peanlib.FinAboveSupport.predAboveGraph p (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))) (Nat.zero_mod (n+1))
  exact Fin.eq_of_val_eq (certificate.trans (Nat.zero_mod n).symm)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_d18abb370fa6
