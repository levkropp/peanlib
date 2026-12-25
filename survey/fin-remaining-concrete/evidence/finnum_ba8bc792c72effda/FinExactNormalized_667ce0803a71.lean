import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_667ce0803a71 : ∀ {n : Nat} [inst : NeZero n], (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1)).succ = (⟨2%(n+2),Nat.mod_lt 2 (Nat.zero_lt_succ (n+1))⟩ : Fin (n+2)) := by
  intro n inst
  have certificate := Replay.arithmetic 
  exact Fin.eq_of_val_eq ((congrArg Nat.succ (certificate (n+1) 1 (1%(n+1)) (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out)) (Peanlib.SubgraphSupport.modGraph 1 (n+1)))).trans (certificate (n+2) 2 (2%(n+2)) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out))) (Peanlib.SubgraphSupport.modGraph 2 (n+2))).symm)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_667ce0803a71
