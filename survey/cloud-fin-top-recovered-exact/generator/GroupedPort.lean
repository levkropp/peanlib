import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.CloudFinTop
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem topEqZero : ∀ {n : Nat} [inst : NeZero n], (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).rev = (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) ↔ n=1 := by
  intro n inst
  have certificate := Replay.arithmetic n (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).rev.val ((Peanlib.SubgraphSupport.subGraph n (Nat.succ (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val)).1 (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).isLt) (Nat.zero_mod n)
  exact Iff.intro (fun e => certificate.mp (congrArg Fin.val e.symm)) (fun e => (Fin.eq_of_val_eq (certificate.mpr e)).symm)
end Peanlib.CloudFinTop
#print axioms Peanlib.CloudFinTop.topEqZero
