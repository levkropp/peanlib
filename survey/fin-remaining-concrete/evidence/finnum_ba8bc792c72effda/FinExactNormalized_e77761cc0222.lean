import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_e77761cc0222 : ∀ {n : Nat} [inst : NeZero n], 1%(n+2)<n+1 := by
  intro n inst
  have certificate := Replay.arithmetic 
  exact show 1%(n+2)<n+1 from (certificate (n+2) 1 (1%(n+2)) (Nat.succ_lt_succ (Nat.zero_lt_succ n)) (Peanlib.SubgraphSupport.modGraph 1 (n+2))).symm ▸ (Nat.succ_lt_succ (Nat.pos_of_ne_zero inst.out))
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_e77761cc0222
