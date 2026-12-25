import GraphSupport
import Arithmetic
import Mathlib.Order.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_091b1b90990e : ∀ {n : Nat} [inst : NeZero n], (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).rev.rev = (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n) := by
  intro n inst
  have certificate := Replay.arithmetic n (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val ((n) - (((⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val) + (1:Nat))) ((n) - (((n) - (((⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val) + (1:Nat))) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (n) (((⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val) + (1:Nat))) (Peanlib.SubgraphSupport.subGraph (n) (((n) - (((⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).val) + (1:Nat))) + (1:Nat))) ( (⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).isLt )
  exact (Fin.eq_of_val_eq ( certificate ))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_091b1b90990e
