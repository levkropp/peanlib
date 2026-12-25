import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6245d08727d3 : ∀ {n : Nat} [inst : NeZero n], (⟨0%n,Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n).succ = (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) := by
  intro n inst
  have certificate := Replay.arithmetic 
  exact Fin.eq_of_val_eq ((congrArg Nat.succ (Nat.zero_mod n)).trans (certificate (n+1) 1 (1%(n+1)) (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out)) (Peanlib.SubgraphSupport.modGraph 1 (n+1))).symm)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_6245d08727d3
