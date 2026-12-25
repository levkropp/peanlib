import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_f328804b7ccf : ∀ {n : Nat} [inst : NeZero n] {i : Fin (n+1)} (h : i ≠ Fin.last n), (⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => h (Fin.eq_of_val_eq e))⟩ : Fin n) = (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) ↔ i = (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) := by
  intro n inst i h
  have certificate := Replay.arithmetic i.val
  exact Iff.intro (fun e => Fin.eq_of_val_eq ((certificate.mp ((congrArg Fin.val e).trans (Nat.zero_mod _))).trans (Nat.zero_mod _).symm)) (fun e => Fin.eq_of_val_eq ((certificate.mpr ((congrArg Fin.val e).trans (Nat.zero_mod _))).trans (Nat.zero_mod _).symm))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_f328804b7ccf
