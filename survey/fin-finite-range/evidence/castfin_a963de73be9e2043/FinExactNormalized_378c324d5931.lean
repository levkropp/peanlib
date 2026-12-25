import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_378c324d5931 : ∀ {n : Nat} [inst : NeZero n] {i : Fin (n+1)} (h : i ≠ Fin.last n), i ≠ (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) → (⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n) ≠ (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) := by
  intro n inst i h hi
  have certificate := Replay.arithmetic i.val
  exact fun e => certificate (fun q => hi (Fin.eq_of_val_eq (q.trans (Nat.zero_mod _).symm))) ((congrArg Fin.val e).trans (Nat.zero_mod _))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_378c324d5931
