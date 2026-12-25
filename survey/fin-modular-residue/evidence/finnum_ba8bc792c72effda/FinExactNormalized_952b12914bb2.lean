import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.SuccPred
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_952b12914bb2 : ∀ {n : Nat} [inst : NeZero n], 0%(n+1) < 1%(n+1) := by
  intro n inst
  have certificate := Replay.arithmetic (n+1) 1 (1%(n+1)) (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out)) (Peanlib.SubgraphSupport.modGraph 1 (n+1))
  exact (Nat.zero_mod (n+1)).symm ▸ (certificate.symm ▸ Nat.zero_lt_succ 0)
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_952b12914bb2
