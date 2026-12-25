import GraphSupport
import Arithmetic
import Mathlib.Data.Fin.Basic
namespace Peanlib.FinStructural
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
theorem exact_fb275da30453 : ∀ {n : Nat} [inst : NeZero n], 0%(n+1)<n := by
  intro n inst
  have certificate := Replay.arithmetic n inst.out
  exact (Nat.zero_mod (n+1)).symm ▸ certificate
end Peanlib.FinStructural
#print axioms Peanlib.FinStructural.exact_fb275da30453
