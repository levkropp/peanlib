import GraphSupport
import Arithmetic
import AboveSupport
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_457113ecdefa : ∀ {n : Nat} [inst : NeZero n] {p : Fin (n+1)} {i : Fin n}, p ≠ (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) → (p.succAbove i = (⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) ↔ i = (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)) := by
  intro n inst p i h
  have certificate := Replay.arithmetic p.val i.val (p.succAbove i).val (Peanlib.FinAboveSupport.aboveGraph p i)  (fun e => h (Fin.eq_of_val_eq (e.trans (Nat.zero_mod _).symm)))
  exact Iff.intro (fun h => Fin.eq_of_val_eq ((certificate.mp ((congrArg Fin.val h).trans (Nat.zero_mod _))).trans (Nat.zero_mod _).symm)) (fun h => Fin.eq_of_val_eq ((certificate.mpr ((congrArg Fin.val h).trans (Nat.zero_mod _))).trans (Nat.zero_mod _).symm))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_457113ecdefa
