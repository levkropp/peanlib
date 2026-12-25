import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e85c45cdf7b9 : ∀ {n : Nat} [inst : NeZero n] (i : Fin n), (i.succ.succAbove (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)) = (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) := by
  intro n inst i
  have certificate := Replay.arithmetic i.val (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val (i.succ.succAbove (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)).val (Peanlib.FinAboveSupport.aboveGraph i.succ (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)) (Nat.zero_mod n)
  exact Fin.eq_of_val_eq (certificate.trans (Nat.zero_mod (n+1)).symm)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_e85c45cdf7b9
