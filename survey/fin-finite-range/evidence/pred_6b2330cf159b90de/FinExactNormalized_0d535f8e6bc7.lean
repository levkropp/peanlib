import GraphSupport
import Arithmetic
import PredAboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_0d535f8e6bc7 : ∀ {n : Nat} [inst : NeZero n] {i : Fin n}, (Peanlib.FinAboveSupport.predAboveClean (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i.succ) = i := by
  intro n inst i
  have certificate := Replay.arithmetic (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val i.val (Peanlib.FinAboveSupport.predAboveClean (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i.succ).val (Peanlib.FinAboveSupport.predAboveGraph (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) i.succ) (Nat.zero_mod n)
  exact Fin.eq_of_val_eq certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_0d535f8e6bc7
