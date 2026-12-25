import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_60428fc5793c : ∀ {n : Nat} [inst : NeZero n], (⟨0%(n+1),Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) ≠ (⟨1%(n+1),Nat.mod_lt 1 (Nat.zero_lt_succ n)⟩ : Fin (n+1)) := by
  intro n inst
  have certificate := Replay.arithmetic (n+1) 1 (1%(n+1)) (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out)) (Peanlib.SubgraphSupport.modGraph 1 (n+1))
  exact fun h => Nat.zero_ne_one ((Nat.zero_mod (n+1)).symm.trans ((congrArg Fin.val h).trans certificate))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_60428fc5793c
